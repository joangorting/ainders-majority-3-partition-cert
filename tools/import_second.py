#!/usr/bin/env python3
"""Turn the raw records of the second proof at order 10 into second_proof/trees_10.txt.

  import_second.py RAW.jsonl [OUT.txt]

This was used once, in the lab; the raw records are not part of the package.  The checks:
 1. every raw line is one well-formed node: a split, or a leaf that the solver refuted and whose
    proof was accepted by both checkers; no node occurs twice; any other result is an error;
 2. every node carries the hash of the formula that second_proof/encode2.py writes for its matrix;
 3. each of the 16 matrices is walked from its root.  A tree in which every branch ends in a leaf
    is written.  A matrix with a missing branch is written as 'open' and its nodes are left out;
 4. in the closed trees no node is left over, and the hash of every leaf formula is computed again;
 5. the written file is read back and compared.
Exit code 0: all 16 matrices closed.  Exit code 3: the file was written, but a matrix is open.
Exit code 1: an error; nothing is written.
"""
import json
import os
import re
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify as V                 # noqa: E402

LEAF = {'root', 'path', 'res', 'rootsha', 'cnfsha', 't', 'lrat', 'check'}
SPLIT = {'root', 'path', 'res', 'rootsha', 'var', 't'}


def raw_name(root):
    """mat:10:3,3,2,2 -> the name of this matrix in the raw records"""
    return 'f10_%s.cnf' % root.split(':')[2].replace(',', '')


def read_raw(path):
    names = {raw_name(r): r for r in V.second_roots(10)}
    R, base = {}, {}
    with open(path, encoding='utf-8') as f:
        for i, l in enumerate(f, 1):
            where = 'raw line %d' % i
            V.need(l.endswith('\n'), where + ': cut off')
            try:
                x = json.loads(l, object_pairs_hook=V.strict_object)
            except ValueError:
                raise V.Failure(where + ': not JSON')
            V.need(type(x) is dict and x.get('res') in ('U', 'S'), where + ': the result is neither a refutation nor a split: %r' % (x.get('res') if type(x) is dict else x))
            V.need(set(x) == (LEAF if x['res'] == 'U' else SPLIT), where + ': wrong fields')
            V.need(type(x['root']) is str and x['root'] in names, where + ': unknown matrix')
            V.need(type(x['path']) is list and all(V.is_int(y) and y != 0 for y in x['path']), where + ': bad path')
            V.need(V.number(x['t']), where + ': bad time')
            for k in ('rootsha', 'cnfsha'):
                V.need(k not in x or (type(x[k]) is str and re.fullmatch('[0-9a-f]{64}', x[k])), where + ': bad hash')
            root = names[x['root']]
            V.need(base.setdefault(root, x['rootsha']) == x['rootsha'], where + ': two formulas for one matrix')
            if x['res'] == 'S':
                V.need(V.is_int(x['var']) and x['var'] > 0, where + ': bad split')
                r = dict(root=root, path=x['path'], split=x['var'])
            else:
                c = x['check']
                V.need(type(c) is list and len(c) == 2 and c[0] == 'c VERIFIED' and type(c[1]) is str and re.fullmatch(r'ACCEPT adds=[1-9]\d*', c[1]),
                       where + ': the proof was not accepted by both checkers')
                V.need(V.is_int(x['lrat']) and x['lrat'] > 0, where + ': bad proof size')
                r = dict(root=root, path=x['path'], cnf_sha256=x['cnfsha'], proof_bytes=x['lrat'], solve_seconds=round(float(x['t']), 2))
            key = (root, tuple(x['path']))
            V.need(key not in R, where + ': node listed twice')
            R[key] = r
    return R, base


def tree(R, root):
    """(lines, nodes in the file order, number of missing branches)"""
    lines, nodes, missing, todo = [], [], 0, [()]
    while todo:
        p = todo.pop()
        r = R.get((root, p))
        if r is None:
            missing += 1
            continue
        nodes.append((root, p))
        if 'split' in r:
            y = r['split']
            V.need(y not in map(abs, p), 'split on a decided variable: %s %s' % (root, list(p)))
            lines.append('S %d\n' % y)
            todo += [p + (y,), p + (-y,)]
        else:
            lines.append('L %s %d %.2f\n' % (r['cnf_sha256'], r['proof_bytes'], r['solve_seconds']))
    return lines, nodes, missing


def convert(raw, out):
    """returns (closed, open)"""
    R, base = read_raw(raw)
    V.say('raw records: %d nodes, sha256 %s' % (len(R), V.sha256(raw)))
    text, keep, closed, opened = [V.TREES_HEAD], {}, [], []
    for root in V.second_roots(10):
        lines, nodes, missing = tree(R, root)
        mine = sum(k[0] == root for k in R)
        V.need(len(nodes) == mine, '%s: %d raw nodes do not belong to the tree' % (root, mine - len(nodes)))
        if root in base:
            h = V.hashlib.sha256(V.build2(root)).hexdigest()
            V.need(h == base[root], '%s: the raw records belong to another formula' % root)
        leaves = [R[k] for k in nodes if 'split' not in R[k]]
        if missing:
            opened.append(root)
            text.append('open %s\n' % root)
            V.say('  %s: OPEN, %d branches missing; %d closed leaves are left out' % (root, missing, len(leaves)))
        else:
            closed.append(root)
            text += ['case %s\n' % root] + lines
            keep.update((k, R[k]) for k in nodes)
            V.say('  %s: closed, %d leaves, proofs %.1f GB, solver %.0f s'
                  % (root, len(leaves), sum(r['proof_bytes'] for r in leaves) / 1e9, sum(r['solve_seconds'] for r in leaves)))
    V.need(closed, 'no closed matrix')
    new = out + '.new'
    try:
        with open(new, 'w', encoding='utf-8', newline='') as f:
            f.writelines(text)
        S, o = V.load_trees(new)
        V.need(dict(S) == keep and o == opened, 'the written file differs from the raw records')
        V.audit('written file', S, closed, V.build2)
        os.replace(new, out)
    finally:
        if os.path.exists(new):
            os.remove(new)
    V.say('written: %s, %d bytes, sha256 %s' % (os.path.basename(out), os.path.getsize(out), V.sha256(out)))
    V.say('%d of 16 matrices closed%s' % (len(closed), '; OPEN: ' + ' '.join(opened) if opened else ': the second proof of order 10 is COMPLETE'))
    return closed, opened


if __name__ == '__main__':
    try:
        V.need(len(sys.argv) in (2, 3), 'usage: import_second.py RAW.jsonl [OUT.txt]')
        sys.exit(3 if convert(sys.argv[1], sys.argv[2] if len(sys.argv) == 3 else os.path.join(V.ROOT, 'second_proof', 'trees_10.txt'))[1] else 0)
    except (V.Failure, OSError, ValueError) as e:
        V.say('FAILED: %s' % e)
        sys.exit(1)
