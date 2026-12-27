#!/usr/bin/env python3
"""Tampering tests: every damaged input must be refused, for the stated reason.
A few undamaged inputs are tested first and must be accepted.
Needs a C and a C++17 compiler and cadical.
Usage: run_tamper_tests.py [files|graph|records|trees|import|log|proofs|program|program-O ...]      (default: all)
program and program-O run the whole program without and with python -O, about a minute each.
"""
import ast
import json
import os
import shutil
import stat
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'tools'))
sys.path.insert(0, os.path.join(ROOT, 'tests'))
import check_log                   # noqa: E402
import import_second               # noqa: E402
import test_cells                  # noqa: E402
import verify as V                 # noqa: E402

TMP = tempfile.mkdtemp(prefix='maj3test_')
PASSED = {'accept': 0, 'refuse': 0}


class TestError(Exception):
    pass


def accept(name, f, *a):
    try:
        r = f(*a)
    except V.Failure as e:
        raise TestError('%s: correct input was refused: %s' % (name, e))
    PASSED['accept'] += 1
    print('ok   accepted  %s' % name, flush=True)
    return r


def refuse(name, reason, f, *a):
    try:
        f(*a)
    except V.Failure as e:
        if reason not in str(e):
            raise TestError('%s: refused, but for another reason: %s' % (name, e))
        PASSED['refuse'] += 1
        print('ok   refused   %-58s [%s]' % (name, reason), flush=True)
        return
    raise TestError('%s: DAMAGED INPUT WAS ACCEPTED' % name)


def write(name, data):
    p = os.path.join(TMP, name)
    with open(p, 'wb' if isinstance(data, bytes) else 'w') as f:
        f.write(data)
    return p


def script(name, text):
    p = write(name, text)
    os.chmod(p, os.stat(p).st_mode | stat.S_IXUSR)
    return p


def quiet(f, *a):
    say, V.say = V.say, lambda *b: None
    try:
        return f(*a)
    finally:
        V.say = say


# ------------------------------------------------------------------------- files
def file_tests():
    def copy():
        d = os.path.join(TMP, 'pkg')
        shutil.rmtree(d, ignore_errors=True)
        shutil.copytree(ROOT, d, ignore=shutil.ignore_patterns('__pycache__'))
        return d

    def damage(name, reason, change):
        d = copy()
        change(d)
        refuse(name, reason, V.check_manifest, d)

    def edit(rel, f):
        def g(d):
            p = os.path.join(d, rel)
            b = open(p, 'rb').read()
            open(p, 'wb').write(f(b))
        return g

    def link(d):
        p = os.path.join(d, 'LICENSE')
        os.rename(p, os.path.join(TMP, 'elsewhere'))
        os.symlink(os.path.join(TMP, 'elsewhere'), p)

    def linked_folder(where):
        def g(d):
            out = os.path.join(TMP, 'outside')
            os.makedirs(out, exist_ok=True)
            open(os.path.join(out, 'note.txt'), 'w').close()
            os.symlink(out, os.path.join(d, where))
        return g
    accept('undamaged package', V.check_manifest, copy())
    damage('one byte changed in the records', 'was altered', edit('first_proof/leaves.jsonl', lambda b: b.replace(b'1', b'2', 1)))
    damage('one byte changed in the formula program', 'was altered', edit('first_proof/encode.py', lambda b: b + b' '))
    damage('file deleted', 'missing files', lambda d: os.remove(os.path.join(d, 'second_proof', 'leaves_7_to_9.jsonl')))
    damage('file added', 'unlisted files', lambda d: open(os.path.join(d, 'extra.txt'), 'w').close())
    damage('file replaced by a link', 'is a link', link)
    damage('linked folder tools/json added (Python could import from it)', 'is a link', linked_folder('tools/json'))
    damage('linked folder added at the top', 'is a link', linked_folder('more'))
    d = copy()
    linked_folder('tools/json')(d)
    q = V.run([sys.executable, '-B', os.path.join(ROOT, 'tools', 'make_manifest.py'), d])
    if q.returncode == 0 or 'contains links' not in q.stdout:
        raise TestError('a manifest was written for a package with links')
    PASSED['refuse'] += 1
    print('ok   refused   writing a manifest for a package with a linked folder', flush=True)
    damage('manifest line repeated', 'listed twice', edit('MANIFEST.sha256', lambda b: b + b.split(b'\n')[0] + b'\n'))
    damage('manifest line removed', 'unlisted files', edit('MANIFEST.sha256', lambda b: b.split(b'\n', 1)[1]))
    damage('manifest line malformed', 'malformed line', edit('MANIFEST.sha256', lambda b: b'xyz\n' + b))
    damage('manifest missing', 'is missing', lambda d: os.remove(os.path.join(d, 'MANIFEST.sha256')))


# ------------------------------------------------------------------------- graph
def graph_tests(enumerator):
    path = os.path.join(ROOT, 'graph', 'graph11.txt')
    lines = open(path).read().split('\n')[:-1]

    def damage(name, reason, new):
        refuse(name, reason, V.check_graph, write('g.txt', '\n'.join(new) + '\n'), enumerator)
    accept('graph on 11 vertices', V.check_graph, path, enumerator)
    damage('graph: an edge removed', 'majority 3-partition exists', lines[:1] + lines[2:])
    damage('graph: the colour of an edge changed', 'majority 3-partition exists', lines[:1] + ['0 1 1'] + lines[2:])
    damage('graph: an edge listed twice', 'listed twice', lines + ['1 0 2'])
    damage('graph: a third colour', 'bad edge', lines[:-1] + ['8 9 3'])
    damage('graph: a loop', 'bad edge', lines + ['4 4 1'])
    damage('graph: a vertex outside the range', 'bad edge', lines + ['4 11 1'])
    damage('graph: wrong number of vertices', '11 vertices expected', ['12'] + lines[1:])
    refuse('graph: the 10-vertex graph instead', '11 vertices expected', V.check_graph, os.path.join(ROOT, 'graph', 'graph10.txt'), enumerator)
    refuse('graph: second program reports something else', 'second enumeration disagrees', V.check_graph, path, script('liar', '#!/bin/sh\necho "n=11 edges=31 maps=177147 majority=6"\n'))


# ----------------------------------------------------------------------- records
def record_tests():
    path = os.path.join(ROOT, 'first_proof', 'leaves.jsonl')
    rows = [json.loads(l) for l in open(path)]
    roots = V.first_roots()

    def structure(new, raw=()):
        text = ''.join(json.dumps(r) + '\n' for r in new) + ''.join(l + '\n' for l in raw)
        return V.walk(V.load_records(write('r.jsonl', text), True), roots)

    def damage(name, reason, new, raw=()):
        refuse('records: ' + name, reason, structure, new, raw)

    def change(i, **kw):
        new = [dict(r) for r in rows]
        new[i].update(kw)
        return new
    leaf = next(i for i, r in enumerate(rows) if len(r['path']) >= 3 and 'split' not in r)
    split = next(i for i, r in enumerate(rows) if len(r['path']) >= 3 and 'split' in r)
    R, S = rows[leaf], rows[split]
    leaves = accept('records of the first proof', structure, rows)
    if sum(map(len, leaves.values())) != 940:
        raise TestError('940 leaves expected')
    damage('a leaf removed', 'missing case', rows[:leaf] + rows[leaf + 1:])
    damage('an inner node removed', 'missing case', rows[:split] + rows[split + 1:])
    damage('a whole case removed', 'missing case: cell:10:2', [r for r in rows if r['root'] != 'cell:10:2'])
    damage('the formula of Lemma 4 removed', 'missing case: triple:7', rows[1:])
    damage('a leaf twice', 'duplicate record', rows + [R])
    damage('a leaf twice with another hash', 'duplicate record', rows + [dict(R, cnf_sha256='0' * 64)])
    damage('a leaf and a split at the same node', 'duplicate record', rows + [dict(root=R['root'], path=R['path'], split=1)])
    damage('a case that is not in the list', 'unknown cases', rows + [dict(R, root='abr:10:3,3,1', path=[])])
    damage('a record below a leaf', 'do not belong to any tree', rows + [dict(R, path=R['path'] + [1])])
    damage('another split variable', 'missing case', change(split, split=S['split'] + 1))
    damage('split on a decided variable', 'split on a decided variable', change(split, split=abs(S['path'][0])))
    damage('a sign changed in a path', 'missing case', change(leaf, path=[-R['path'][0]] + R['path'][1:]))
    damage('path entry of the wrong type', 'bad path', change(leaf, path=[True] + R['path'][1:]))
    damage('path entry zero', 'bad path', change(leaf, path=[0] + R['path'][1:]))
    damage('an extra field', 'wrong fields', change(leaf, note='x'))
    damage('a missing field', 'wrong fields', [dict(r) if i != leaf else {k: v for k, v in r.items() if k != 'cnf_sha256'} for i, r in enumerate(rows)])
    damage('a hash that is not a hash', 'bad hash', change(leaf, cnf_sha256='VERIFIED'))
    for name, kw in (('a negative proof size', dict(proof_bytes=-4)), ('a proof size that is not an integer', dict(proof_bytes=4.0)), ('a proof size true', dict(proof_bytes=True)),
                     ('a time that is text', dict(solve_seconds='unknown')), ('a negative time', dict(solve_seconds=-1)),
                     ('a time that is not a number (NaN)', dict(solve_seconds=float('nan'))), ('an infinite time', dict(solve_seconds=float('inf')))):
        damage(name, 'bad size or time', change(leaf, **kw))
    damage('a repeated key in a line', 'repeated key', rows, ['{"root":"a","root":"b","path":[],"split":1}'])
    damage('a truncated line', 'not JSON', rows, ['{"root":"cell:10:1","path":['])

    def full(new, build):
        text = ''.join(json.dumps(r) + '\n' for r in new)
        some = ['cell:10:1', 'abr:9:3,3,1']
        return quiet(V.audit, 'test', V.load_records(write('r.jsonl', text), True), some, build)
    few = [r for r in rows if r['root'] in ('cell:10:1', 'abr:9:3,3,1')]
    k = next(i for i, r in enumerate(few) if 'split' not in r)
    accept('coverage audit of two cases', full, few, V.build1)
    refuse('records: a leaf hash changed', 'formula hash differs', full, few[:k] + [dict(few[k], cnf_sha256='0' * 64)] + few[k + 1:], V.build1)

    def without_last_clause(root):
        head, body = V.build1(root).split(b'\n', 1)
        _, _, nv, nc = head.split()
        return b'p cnf %s %d\n' % (nv, int(nc) - 1) + body[:body[:-1].rfind(b'\n') + 1]

    def other_clause(root):
        t = V.build1(root)
        return t.replace(b'\n-1 -2 0\n', b'\n1 2 0\n', 1)
    refuse('formula program leaves out a clause', 'formula hash differs', full, few, without_last_clause)
    refuse('formula program writes another clause', 'formula hash differs', full, few, other_clause)

    order = V.encode2.ORDER[10]
    try:
        V.encode2.ORDER[10] = order[:-1]
        refuse('second proof: a matrix left out', 'do not cover everything', V.second_roots, 10)
        V.encode2.ORDER[10] = order + [(1, 1, 1, 7)]
        refuse('second proof: a matrix listed twice up to exchange', 'overlap', V.second_roots, 10)
    finally:
        V.encode2.ORDER[10] = order


# ------------------------------------------- compact records of the second proof, order 10
def small_trees():
    """raw records and compact lines of the matrices with few leaves, from the shipped file"""
    R, _ = V.load_trees(os.path.join(ROOT, 'second_proof', 'trees_10.txt'))
    count = {}
    for k in R:
        count[k[0]] = count.get(k[0], 0) + 1
    few = [r for r in count if count[r] < 200]
    if len(few) < 5 or max(count[r] for r in few) < 3:
        raise TestError('no suitable small trees')
    return R, few


def tree_tests():
    path = os.path.join(ROOT, 'second_proof', 'trees_10.txt')
    lines = open(path).read().split('\n')[:-1]
    want = V.second_roots(10)

    def structure(lines, end='\n'):
        d = os.path.join(TMP, 'pk')
        os.makedirs(os.path.join(d, 'second_proof'), exist_ok=True)
        with open(os.path.join(d, 'second_proof', 'trees_10.txt'), 'w') as f:
            f.write('\n'.join(lines) + end)
        R, closed, opened = V.second_order_10(d)
        return V.walk(R, closed), closed, opened

    def damage(name, reason, *a):
        refuse('trees: ' + name, reason, structure, *a)
    leaves, closed, opened = accept('compact records of order 10 (%d leaves)' % sum(l.startswith('L ') for l in lines), structure, lines)
    if sorted(closed + opened) != sorted(want) or sum(map(len, leaves.values())) != sum(l.startswith('L ') for l in lines):
        raise TestError('closed and open matrices are not the 16 matrices, or a leaf is missing')
    i = next(k for k, l in enumerate(lines) if l.startswith('S '))
    j = next(k for k, l in enumerate(lines) if k > i and l.startswith('L '))
    c = max(k for k in range(i) if lines[k].startswith('case '))
    e = next(k for k in range(c + 1, len(lines)) if lines[k].startswith(('case ', 'open ')))
    name = lines[c].split()[1]
    damage('a leaf removed', 'missing case', lines[:j] + lines[j + 1:])
    damage('the last leaf of a tree removed', 'missing case', lines[:e - 1] + lines[e:])
    damage('the file cut off', 'missing case', lines[:j])
    damage('cut off in the middle of a line', 'malformed line', lines[:j] + [lines[j][:30]], '')
    damage('a split removed', 'does not belong to any tree', lines[:i] + lines[i + 1:])
    damage('a leaf too many', 'does not belong to any tree', lines[:e] + [lines[j]] + lines[e:])
    damage('a whole matrix removed, not stated to be open', 'missing case', lines[:c] + lines[e:])
    damage('a matrix that is closed and stated to be open', 'listed twice', lines + ['open ' + name])
    damage('a matrix twice', 'listed twice', lines + lines[c:e])
    damage('a matrix stated to be open that does not exist', 'not in the list', lines + ['open mat:10:9,1,0,0'])
    damage('a tree of a matrix that does not exist', 'unknown cases', lines + ['case mat:10:1,1,1,7', lines[j]])
    damage('a matrix with another name of the same class', 'unknown cases', lines[:c] + ['case mat:10:' + ','.join(name.split(':')[2].split(',')[::-1])] + lines[c + 1:])
    if opened:
        k = lines.index('open ' + opened[0])
        damage('the open matrix not mentioned', 'missing case', lines[:k] + lines[k + 1:])
        damage('the open matrix presented as closed, without a tree', 'missing case', lines[:k] + ['case ' + opened[0]] + lines[k + 1:])
    damage('split on a decided variable', 'split on a decided variable', lines[:i + 1] + [lines[i]] + lines[i + 1:j] + lines[j:j + 1] + lines[j:])
    damage('no first line', 'wrong first line', lines[1:])
    for what, l in (('another letter', 'X' + lines[j][1:]), ('a short hash', lines[j].replace(lines[j].split()[1], '0' * 63)), ('a negative size', 'L %s -5 1.00' % ('0' * 64)),
                    ('a time that is not a number', 'L %s 5 nan' % ('0' * 64)), ('no size', 'L ' + '0' * 64), ('an additional field', lines[j] + ' ok'), ('split variable zero', 'S 0'), ('an empty line', '')):
        damage('malformed line: ' + what, 'malformed line', lines[:j] + [l] + lines[j + 1:])

    R, few = small_trees()
    r = next(x for x in few if len([k for k in R if k[0] == x]) == 1)
    one = {k: x for k, x in R.items() if k[0] == r}
    accept('coverage audit of a compact case', lambda: quiet(V.audit, 'test', one, [r], V.build2))
    bad = {k: dict(x, cnf_sha256='0' * 64) for k, x in one.items()}
    refuse('trees: a leaf hash changed', 'formula hash differs', lambda: quiet(V.audit, 'test', bad, [r], V.build2))


def import_tests():
    """tools/import_second.py on raw records that are made up from the shipped small trees"""
    R, few = small_trees()
    base = {r: V.hashlib.sha256(V.build2(r)).hexdigest() for r in few}

    def raw(r):
        x = dict(root=import_second.raw_name(r['root']), path=r['path'], rootsha=base[r['root']], t=1.0)
        if 'split' in r:
            return dict(x, res='S', var=r['split'])
        return dict(x, res='U', cnfsha=r['cnf_sha256'], lrat=r['proof_bytes'], check=['c VERIFIED', 'ACCEPT adds=5'])
    rows = [raw(x) for k, x in R.items() if k[0] in few]
    out = os.path.join(TMP, 'out.txt')

    def convert(rows, end=''):
        if os.path.exists(out):
            os.remove(out)
        try:
            return quiet(import_second.convert, write('raw.jsonl', ''.join(json.dumps(x) + '\n' for x in rows) + end), out)
        except V.Failure:
            if os.path.exists(out) or os.path.exists(out + '.new'):
                raise TestError('a file was written although the raw records were refused')
            raise
    closed, opened = accept('import: raw records of the small matrices', convert, rows[::-1])
    if closed != few or len(closed) + len(opened) != 16:
        raise TestError('wrong list of closed matrices')
    S, o = V.load_trees(out)
    if o != opened or {k: x.get('cnf_sha256', x.get('split')) for k, x in S.items()} != {k: x.get('cnf_sha256', x.get('split')) for k, x in R.items() if k[0] in few}:
        raise TestError('the import changed the records')
    big = max(few, key=lambda r: sum(k[0] == r for k in R))
    i = next(k for k, x in enumerate(rows) if x['root'] == import_second.raw_name(big) and x['res'] == 'U')
    s = next(k for k, x in enumerate(rows) if x['root'] == import_second.raw_name(big) and x['res'] == 'S')
    closed, opened = accept('import: with a leaf missing the matrix is open', convert, rows[:i] + rows[i + 1:])
    if big in closed or big not in opened:
        raise TestError('A MATRIX WITH A MISSING LEAF IS CALLED CLOSED')

    def damage(name, reason, new, end=''):
        refuse('import: ' + name, reason, convert, new, end)

    def change(k, **kw):
        return rows[:k] + [dict(rows[k], **kw)] + rows[k + 1:]
    damage('a node twice', 'listed twice', rows + [rows[i]])
    damage('a satisfiable leaf', 'neither a refutation nor a split', change(i, res='SAT'))
    damage('a refused proof', 'neither a refutation nor a split', change(i, res='BADPROOF'))
    damage('first checker did not accept', 'not accepted by both checkers', change(i, check=['c NOT VERIFIED', 'ACCEPT adds=5']))
    damage('second checker did not accept', 'not accepted by both checkers', change(i, check=['c VERIFIED', 'REJECT no conflict']))
    damage('only one checker', 'not accepted by both checkers', change(i, check=['c VERIFIED']))
    damage('another leaf formula', 'formula hash differs', change(i, cnfsha='0' * 64))
    damage('another root formula', 'two formulas for one matrix', change(i, rootsha='0' * 64))
    damage('another root formula everywhere', 'belong to another formula', [dict(x, rootsha='0' * 64) if x['root'] == import_second.raw_name(big) else x for x in rows])
    damage('an unknown matrix', 'unknown matrix', change(i, root='f10_1117.cnf'))
    damage('another split variable', 'do not belong to the tree', change(s, var=rows[s]['var'] + 1))
    damage('a node outside the tree', 'do not belong to the tree', rows + [dict(rows[i], path=rows[i]['path'] + [1])])
    damage('cut off in the middle of a line', 'cut off', rows, '{"root": "f10')


# --------------------------------------------------------- logs of an earlier run
def leaf_records():
    """the leaves of the first proof and of the complete part of the second proof"""
    out = []
    for path, with_proof in (('first_proof/leaves.jsonl', True), ('second_proof/leaves_7_to_9.jsonl', False)):
        out += [r for r in V.load_records(os.path.join(ROOT, path), with_proof).values() if 'split' not in r]
    return out


def invented_log():
    """a leaf list in the right form for a run that never took place"""
    return [dict(root=r['root'], path=r['path'], cnf_sha256=r['cnf_sha256'], proof_sha256=r.get('proof_sha256', '0' * 64),
                 seconds=1.0, same_proof=True if 'proof_sha256' in r else None) for r in leaf_records()]


def log_tests():
    rows = invented_log()

    def text(rows):
        return ''.join(json.dumps(r) + '\n' for r in rows)

    def damage(name, reason, data):
        refuse('log: ' + name, reason, V.read_leaf_log, write('l.jsonl', data))
    accept('a leaf list in the right form', V.read_leaf_log, write('l.jsonl', text(rows)))
    for x in ('first_proof/leaves.jsonl', 'second_proof/leaves_7_to_9.jsonl'):
        damage('the shipped records %s' % x, 'not a line written by a full run', open(os.path.join(ROOT, x)).read())
    damage('a line of the records without the inner nodes', 'not a line written by a full run', text(leaf_records()[:1]))
    damage('only case, path and formula hash', 'not a line written by a full run', text([{k: rows[0][k] for k in ('root', 'path', 'cnf_sha256')}]))
    damage('a leaf twice', 'listed twice', text(rows + rows[:1]))
    damage('cut off in the middle of a line', 'not JSON', text(rows)[:-20])
    damage('a proof hash that is not a hash', 'bad hash', text([dict(rows[0], proof_sha256=None)]))
    for name, kw in (('same_proof 1 instead of true', dict(same_proof=1)), ('a time that is not a number (NaN)', dict(seconds=float('nan'))),
                     ('a negative time', dict(seconds=-1)), ('a time true', dict(seconds=True))):
        damage(name, 'bad value', text([dict(rows[0], **kw)]))

    # does a shipped log belong to the package?
    listed = ['  %s  %s\n' % (V.sha256(os.path.join(ROOT, p)), p) for p in V.program_files(ROOT)]

    R10, _, open10 = V.second_order_10(ROOT)
    closing = {k: '\n'.join(V.full_check_text(open10, k)) + '\n' for k in (False, True)}
    passed = 'FULL CHECK PASSED in 1 s.\n' + closing[False]

    def belongs(listed, rows, end=passed, stated=None, before=''):
        l = write('leaves.jsonl', text(rows))
        head = before + 'started 2026-01-01 00:00 UTC\nmode full; x\n1. Files\n' + ''.join(listed) + '2. a\n3. b\n4. c\n5. d\n6. e\n'
        head += '  leaf list: %d lines, sha256 %s\n' % (len(rows), stated or V.sha256(l))
        return check_log.check(ROOT, write('run.log', head + end), l)
    accept('a log with the hashes of this package', belongs, listed, rows)
    more = [dict(root=r['root'], path=r['path'], cnf_sha256=r['cnf_sha256'], proof_sha256='0' * 64, seconds=1.0, same_proof=None) for r in R10.values() if 'split' not in r]
    accept('a log of a run that also solved order 10 of the second proof', belongs, listed, rows + more, 'FULL CHECK PASSED in 1 s.\n' + closing[True])
    refuse('log that claims order 10 of the second proof without its leaves', 'leaves are missing', belongs, listed, rows, 'FULL CHECK PASSED in 1 s.\n' + closing[True])
    refuse('log with leaves of order 10 that it does not claim', 'leaves are missing', belongs, listed, rows + more)
    refuse('log with the beginning of another run at the end', 'did not pass', belongs, listed, rows, passed + 'started 2026-01-01 00:00 UTC\n1. Files\n')
    refuse('log with the beginning of another run in front', 'exactly one full run', belongs, listed, rows, passed, None, 'started 2026-01-01 00:00 UTC\n')
    refuse('log without the closing lines', 'did not pass', belongs, listed, rows, 'FULL CHECK PASSED in 1 s.\n')
    refuse('log of a run on another program file', 'belongs to other files', belongs, ['  %s%s' % ('0' * 64, listed[0][66:])] + listed[1:], rows)
    refuse('log that leaves out a program file', 'belongs to other files', belongs, listed[1:], rows)
    refuse('log of a failed run', 'did not pass', belongs, listed, rows, 'FAILED: x\n')
    refuse('log of a resumed run', 'did not pass', belongs, listed, rows, 'RESUMED RUN FINISHED in 1 s. This is NOT a full check.\n')
    refuse('leaf list of another run', 'not the one of this run', belongs, listed, rows, passed, '0' * 64)
    refuse('leaf list with a leaf missing', 'leaves are missing', belongs, listed, rows[1:])
    refuse('leaf list with another formula hash', 'other formula hash', belongs, listed, [dict(rows[0], cnf_sha256='0' * 64)] + rows[1:])
    refuse('leaf list with another proof hash', 'other proof hash', belongs, listed, [dict(rows[0], proof_sha256='0' * 64)] + rows[1:])


# ------------------------------------------------------------- solver and proofs
# A dishonest solver: it solves nothing, replaces the formula by "1 and not 1" and "proves" that.
# $5 and $6 are the formula and the proof file in the call of the solver.
OVERWRITE = 'printf "p cnf 1 2\\n1 0\\n-1 0\\n" > "$5"\necho "3 0 1 2 0" > "$6"\n'


def proof_tests(tools):
    bases = V.Bases(V.build1)
    (head, body, tail), h = bases.leaf('abr:7:4,1,1', [])
    rec = dict(root='abr:7:4,1,1', path=[], cnf_sha256=h)
    accept('solver and checkers on a small case', V.solve_leaf, tools, bases, rec)
    refuse('solving a leaf with another hash', 'formula hash differs', V.solve_leaf, tools, bases, dict(rec, cnf_sha256='1' * 64))
    refuse('a path outside the formula', 'path outside', V.solve_leaf, tools, bases, dict(rec, path=[10 ** 6]))
    cnf = write('f.cnf', head + body + tail)
    proof = os.path.join(TMP, 'f.lrat')
    V.run([tools.cadical, '-q', '-n', '--lrat', '--no-binary', cnf, proof])
    good = open(proof).read()
    lines = good.split('\n')[:-1]
    own = V.Tools(tools.bin_dir, TMP)
    own.external = None                               # test the checker of this package alone

    def check(text, formula=cnf):
        return V.accepted(own, formula, write('p.lrat', text))

    def damage(name, reason, text, formula=cnf):
        refuse('proof: ' + name, 'proof refused', check, text, formula)
        out = V.run([own.check, formula, os.path.join(TMP, 'p.lrat')]).stdout
        if reason not in out:
            raise TestError('%s: another reason: %s' % (name, out))
    accept('undamaged proof', check, good)
    steps = [i for i, l in enumerate(lines) if l.split()[1] != 'd']
    i = next(k for k in steps if len(lines[k].split(' 0 ')[1].split()) > 3)
    t = lines[i].split(' ')
    z = t.index('0')

    def with_line(k, l):
        return '\n'.join(lines[:k] + [l] + lines[k + 1:]) + '\n'
    damage('empty file', 'not derived', '')
    damage('last step missing', 'not derived', '\n'.join(lines[:steps[-1]]) + '\n')
    damage('cut off in the middle of a line', 'REJECT', good[:len(good) // 2])
    damage('hints of a step removed', 'no conflict', with_line(i, ' '.join(t[:z + 1] + ['0'])))
    damage('only the empty clause, without hints', 'no conflict', '%d 0 0\n' % (int(t[0])))
    damage('unknown clause as a hint', 'unknown clause', with_line(i, ' '.join(t[:z + 1] + ['99999999'] + t[z + 2:])))
    damage('RAT hint', 'RAT step', with_line(i, ' '.join(t[:z + 1] + ['-1'] + t[z + 2:])))
    damage('clause number used again', 'do not increase', with_line(i, ' '.join(['1'] + t[1:])))
    damage('variable outside the formula', 'out of range', with_line(i, ' '.join([t[0], '99999999'] + t[1:])))
    damage('text instead of numbers', 'not derived', 's VERIFIED\nc VERIFIED\n')
    (h9, b9, _), _ = bases.leaf('abr:8:5,1,1', [])
    damage('proof of another formula', 'REJECT', good, write('other.cnf', h9 + b9))
    weak = head.split()
    damage('formula without its first 200 clauses', 'REJECT', good, write(
        'weak.cnf', b'p cnf %s %d\n' % (weak[2], int(weak[3]) - 200) + b'\n'.join(body.split(b'\n')[200:])))
    damage('formula with a wrong clause count', 'malformed formula', good, write('count.cnf', b'p cnf %s %d\n' % (weak[2], int(weak[3]) + 1) + body))

    # what the checkers do not look at (see the head of lrat_check.cpp); the refutation is complete without it
    def both(text):
        own.external = None
        V.accepted(own, tiny, write('p.lrat', text))
        if tools.external:
            own.external = tools.external
            try:
                V.accepted(own, tiny, os.path.join(TMP, 'p.lrat'))
            finally:
                own.external = None
    tiny = write('tiny.cnf', 'p cnf 3 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n')
    accept('proof: a small correct proof', both, '5 2 0 1 2 0\n6 0 5 3 4 0\n')
    accept('proof: an unknown and a negative hint after the conflict (not looked at)', both, '5 2 0 1 2 99 -98 0\n6 0 5 3 4 0\n')
    accept('proof: text after the empty clause (not read)', both, '5 2 0 1 2 0\n6 0 5 3 4 0\nmeaningless\n')
    for name, reason, t in (('a wrong step that no later step uses', 'not unit', '5 3 0 1 0\n6 2 0 1 2 0\n7 0 6 3 4 0\n'),
                            ('a negative hint before the conflict', 'RAT step', '5 2 0 -1 1 2 0\n6 0 5 3 4 0\n'),
                            ('a deleted clause as a hint', 'unknown clause', '5 d 1 0\n5 2 0 1 2 0\n6 0 5 3 4 0\n'),
                            ('a clause on a new variable without a reason', 'no conflict', '5 3 0 0\n6 2 0 1 2 0\n7 0 6 3 4 0\n')):
        damage(name, reason, t, tiny)
    # a satisfiable formula: the last step gives no conflict.  Some versions of lrat-check accept this step.
    sat3 = write('sat3.cnf', 'p cnf 3 3\n1 2 0\n-1 2 0\n1 -2 0\n')
    for name, t in (('empty clause without hints', '4 0 0\n'), ('empty clause whose hints give no conflict', '4 2 0 1 2 0\n5 0 4 3 0\n')):
        damage(name + ', satisfiable formula', 'no conflict', t, sat3)
        if tools.external:
            q = V.run([tools.external, sat3, os.path.join(TMP, 'p.lrat')])
            print('     note: the installed lrat-check %s this' % ('ACCEPTS' if q.returncode == 0 and 'c VERIFIED' in q.stdout else 'refuses'), flush=True)

    def with_solver(text, external=None):
        T = V.Tools(tools.bin_dir, TMP)
        T.cadical = script('fake_solver', '#!/bin/sh\n' + text) if text else tools.cadical
        T.external = script('fake_checker', '#!/bin/sh\n' + external) if external else None
        return V.solve_leaf(T, bases, rec)
    refuse('solver reports SAT', 'did not report UNSAT', with_solver, 'exit 10\n')
    refuse('solver gives up', 'did not report UNSAT', with_solver, 'exit 0\n')
    refuse('solver crashes', 'did not report UNSAT', with_solver, 'kill -9 $$\n')
    refuse('solver claims UNSAT without a proof', 'no proof was written', with_solver, 'exit 20\n')
    refuse('solver claims UNSAT with an empty proof', 'proof refused', with_solver, ': > "$6"\nexit 20\n')
    refuse('solver claims UNSAT with a false proof', 'proof refused', with_solver, 'echo "99999999 0 1 2 3 0" > "$6"\nexit 20\n')
    changed = 'changed its input file'
    refuse('solver overwrites the formula and proves the new one', changed, with_solver, OVERWRITE + 'exit 20\n')
    refuse('the same, and the second checker agrees', changed, with_solver, OVERWRITE + 'exit 20\n', 'echo "c VERIFIED"\n')
    refuse('the same, and the formula is restored afterwards', 'proof refused', with_solver,
           'cp "$5" "$5.old"\n' + OVERWRITE + 'mv "$5.old" "$5"\nexit 20\n')
    refuse('solver replaces the formula by a link', changed, with_solver, 'mv "$5" "$5.old"\nln -s "$5.old" "$5"\n: > "$6"\nexit 20\n')
    refuse('solver deletes the formula', changed, with_solver, OVERWRITE + 'rm "$5"\nexit 20\n')
    refuse('solver gives a correct proof but changes the formula', changed, with_solver,
           '"%s" "$@"\necho "c" >> "$5"\nexit 20\n' % tools.cadical)
    refuse('proof file is a link', 'no proof was written', with_solver, 'ln -s "%s" "$6"\nexit 20\n' % proof)
    refuse('second checker changes the formula', 'changed during the check', with_solver, '', 'echo c >> "$1"\necho "c VERIFIED"\n')
    refuse('second checker changes the proof', 'changed during the check', with_solver, '', 'echo c >> "$2"\necho "c VERIFIED"\n')
    refuse('second checker says NOT VERIFIED', 'refused by lrat-check', with_solver, '', 'echo "c NOT VERIFIED"\n')
    refuse('second checker crashes after its verdict', 'refused by lrat-check', with_solver, '', 'echo "c VERIFIED"\nexit 1\n')

    # a satisfiable formula must never pass: a real bad graph at order 11
    F = V.encode.build('abr:11:5,4,1')
    text = F.text()
    sat = V.Bases(lambda root: text)
    units = []
    rows = [tuple(map(int, l.split())) for l in open(os.path.join(ROOT, 'graph', 'graph11_case.txt')) if l.strip()][1:]
    edges = {(u, v): c for u, v, c in rows}
    for u, v in F.pairs:
        for c in (0, 1):
            units.append((1 if edges.get((u, v)) == c + 1 else -1) * F.x(u, v, c))
    _, hs = sat.leaf('x', units)
    refuse('a satisfiable formula as a leaf', 'did not report UNSAT', V.solve_leaf, tools, sat, dict(root='x', path=units, cnf_sha256=hs))
    # a log that belongs to other records is refused before anything is solved or written
    line = dict(root=rec['root'], path=[], cnf_sha256=h, proof_sha256='2' * 64, seconds=1, same_proof=None)

    def resumed(*rows):
        p = write('log.jsonl', ''.join(json.dumps(x) + '\n' for x in rows))
        done = V.resumed_leaves(p, [(bases, rec)])
        return quiet(V.solve_all, 'test', tools, [(bases, rec)], 1, p, done), len(V.read_leaf_log(p))
    if accept('a log of the same leaf is trusted', resumed, line) != ((0, 1), 1) or accept('an empty log, the leaf is solved', resumed) != ((1, 0), 1):
        raise TestError('wrong number of leaves taken from a log')
    refuse('a log line with another formula hash', 'another formula hash', resumed, dict(line, cnf_sha256='2' * 64))
    refuse('a log line of a leaf that is not in this run', 'not a leaf of this run', resumed, dict(line, path=[1]))
    log = write('log.jsonl', open(os.path.join(ROOT, 'first_proof', 'leaves.jsonl')).read())
    refuse('the shipped records used as the log', 'not a line written by a full run', V.resumed_leaves, log, [(bases, rec)])
    # the positive control must not rely on the word of the solver
    F = V.encode.Formula(3)
    F.cl += [[1], [-1]]
    lie = script('fake_solver', '#!/bin/sh\necho "s SATISFIABLE"\necho "v 1 -2 -3 -4 -5 -6 0"\nexit 10\n')
    wrong = 'assignment of the solver is wrong'
    refuse('solver claims an assignment that is wrong', wrong, V.has_model, lie, F, os.path.join(TMP, 'm.cnf'))
    lie = script('fake_solver', '#!/bin/sh\necho "s SATISFIABLE"\necho "v 1 -1 0"\nexit 10\n')
    refuse('solver claims an assignment with 1 and not 1', wrong, V.has_model, lie, F, os.path.join(TMP, 'm.cnf'))
    old, test_cells.CADICAL = test_cells.CADICAL, lie
    try:
        refuse('the same in test_cells.py', wrong, test_cells.Solver(TMP).solve, F, [])
    finally:
        test_cells.CADICAL = old
    old = os.environ.get('LRAT_CHECK')
    try:
        os.environ['LRAT_CHECK'] = '/nonexistent/lrat-check'
        refuse('LRAT_CHECK names a program that does not exist', 'LRAT_CHECK is set', V.Tools, tools.bin_dir, TMP)
    finally:
        os.environ.pop('LRAT_CHECK')
        if old is not None:
            os.environ['LRAT_CHECK'] = old


# ------------------------------------------------------------- the whole program
def program_tests(flag):
    for d, _, names in os.walk(ROOT):
        for x in names:
            if x.endswith('.py'):
                tree = ast.parse(open(os.path.join(d, x)).read())
                if any(isinstance(t, ast.Assert) for t in ast.walk(tree)):
                    raise TestError('assert statement in ' + x)
    accept('no assert statement in any Python file', lambda: None)
    pkg = os.path.join(TMP, 'pkg')

    def start(change, env, *args, manifest=True):
        shutil.rmtree(pkg, ignore_errors=True)
        shutil.copytree(ROOT, pkg, ignore=shutil.ignore_patterns('__pycache__'))
        if change:
            change()
        if change and manifest:
            subprocess.run([sys.executable, '-B', os.path.join(ROOT, 'tools', 'make_manifest.py'), pkg], stdout=subprocess.DEVNULL, check=True)
        q = subprocess.run(['sh', os.path.join(pkg, 'verify_all.sh')] + list(args), stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, universal_newlines=True, env=dict(os.environ, PYTHON=sys.executable, **env))
        return q

    def expect(name, reason, change, env, *args, manifest=True):
        q = start(change, env, *args, manifest=manifest)
        if q.returncode == 0 or 'PASSED' in q.stdout or reason not in q.stdout:
            raise TestError('%s: exit code %d\n%s' % (name, q.returncode, q.stdout))
        PASSED['refuse'] += 1
        print('ok   refused   %-58s [%s]' % (name, reason), flush=True)

    def drop_leaf():
        p = os.path.join(pkg, 'first_proof', 'leaves.jsonl')
        rows = open(p).readlines()
        open(p, 'w').writelines(rows[:-1])

    def drop_leaf_10():
        p = os.path.join(pkg, 'second_proof', 'trees_10.txt')
        rows = open(p).readlines()
        k = max(i for i, l in enumerate(rows) if l.startswith('L '))
        open(p, 'w').writelines(rows[:k] + rows[k + 1:])

    def weaken():
        p = os.path.join(pkg, 'first_proof', 'encode.py')
        s = open(p).read()
        t = s.replace("if max(map(len, P)) <= a:", "if max(map(len, P)) < a:")
        if s == t:
            raise TestError('nothing to damage')
        open(p, 'w').write(t)

    def linked_folder():
        out = os.path.join(TMP, 'outside')
        os.makedirs(out, exist_ok=True)
        os.symlink(out, os.path.join(pkg, 'tools', 'json'))
    # this solver answers honestly in the positive control and cheats whenever a proof is wanted
    evil = script('evil_solver', '#!/bin/sh\ncase "$*" in *--lrat*) :;; *) exec "%s" "$@";; esac\n%sexit 20\n'
                  % (shutil.which(os.environ.get('CADICAL', 'cadical')), OVERWRITE))
    records = write('records_as_log.jsonl', ''.join(open(os.path.join(ROOT, d, x)).read() for d, x in (
        ('first_proof', 'leaves.jsonl'), ('second_proof', 'leaves_7_to_9.jsonl'))))
    invented = write('invented_log.jsonl', ''.join(json.dumps(r) + '\n' for r in invented_log()))
    e = {'PYTHON_OPTIONS': flag}
    tag = ' (python %s)' % (flag or 'without -O')
    expect('whole program: last record removed, new manifest' + tag, 'missing case', drop_leaf, e, 'quick')
    expect('whole program: a leaf of order 10 of the second proof removed' + tag, 'missing case', drop_leaf_10, e, 'quick')
    expect('whole program: formula program changed, new manifest' + tag, 'formula hash differs', weaken, e, 'quick')
    expect('whole program: solver overwrites the formula, quick' + tag, 'changed its input file', None, dict(e, CADICAL=evil), 'quick')
    expect('whole program: linked folder tools/json' + tag, 'is a link', linked_folder, e, 'quick', manifest=False)
    if flag:
        return
    expect('whole program: solver overwrites the formula, full', 'changed its input file', None, {'CADICAL': evil}, 'full')
    expect('whole program: the shipped records used as the log', 'not a line written by a full run', None, {}, 'full', '--log', records, '--resume')
    expect('whole program: invented log, no leaf solved', 'This is NOT a full check', None, {}, 'full', '--log', invented, '--resume')
    expect('whole program: old log without --resume', 'log file exists already', None, {}, 'full', '--log', records)
    old = write('old_log.jsonl', json.dumps(dict(invented_log()[0], cnf_sha256='0' * 64)) + '\n')
    expect('whole program: resumed log of other records', 'another formula hash', None, {}, 'full', '--log', old, '--resume')
    expect('whole program: LRAT_CHECK names no program', 'LRAT_CHECK is set', None, {'LRAT_CHECK': '/nonexistent/lrat-check'}, 'quick')
    expect('whole program: solver not installed', 'was not found', None, {'CADICAL': '/nonexistent/cadical'}, 'quick')
    expect('whole program: unknown mode', 'usage', None, {}, 'fast')


def main():
    parts = {'files': file_tests, 'graph': lambda: graph_tests(tools.enumerator), 'records': record_tests, 'trees': tree_tests, 'import': import_tests, 'log': log_tests,
             'proofs': lambda: proof_tests(tools), 'program': lambda: program_tests(''), 'program-O': lambda: program_tests('-O')}
    chosen = sys.argv[1:] or list(parts)
    if not set(chosen) <= set(parts):
        raise TestError('unknown part')
    for src, cc, std in (('enumerate_graph.c', os.environ.get('CC', 'cc'), []), ('small_orders.cpp', os.environ.get('CXX', 'c++'), ['-std=c++17']),
                         ('lrat_check.cpp', os.environ.get('CXX', 'c++'), ['-std=c++17'])):
        subprocess.run([cc, '-O2'] + std + ['-o', os.path.join(TMP, src.split('.')[0]), os.path.join(ROOT, 'tools', src)], check=True)
    tools = V.Tools(TMP, TMP)
    tools.bin_dir = TMP
    for x in chosen:
        parts[x]()
    print('TAMPER TESTS PASSED (%s): %d damaged inputs refused, %d correct inputs accepted' % (' '.join(chosen), PASSED['refuse'], PASSED['accept']))


if __name__ == '__main__':
    try:
        main()
    except (TestError, V.Failure) as e:
        print('TAMPER TESTS FAILED:', e)
        sys.exit(1)
    finally:
        shutil.rmtree(TMP, ignore_errors=True)
