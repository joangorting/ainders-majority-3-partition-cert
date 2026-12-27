#!/usr/bin/env python3
"""Verifier.  Normally started by verify_all.sh; see README.md for the exact scope.

  verify.py --mode quick [--sample K] [--seed S]
  verify.py --mode full  [--second-order-10] [--log FILE [--resume]]

The records of the second proof at order 10 say which matrices are closed and which are open
(second_proof/trees_10.txt); everything that is printed about that part follows from this file.

Failures raise Failure and end with exit code 1.  A resumed run (--resume) is never
reported as a full check; it ends with exit code 3.  No check uses the assert statement,
so python -O does not switch anything off.  Standard library only (Python 3.8+).
"""
import argparse
import hashlib
import json
import math
import os
import random
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import threading
import time
from collections import OrderedDict
from concurrent.futures import ThreadPoolExecutor, as_completed
from itertools import product

sys.dont_write_bytecode = True     # keep the package folder unchanged
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in ('tools', 'first_proof', 'second_proof'):
    sys.path.insert(0, os.path.join(ROOT, d))
import encode                      # noqa: E402
import encode2                     # noqa: E402
import good_triple                 # noqa: E402
from make_manifest import package_files, package_links, sha256   # noqa: E402


class Failure(Exception):
    pass


def need(ok, msg):
    if not ok:
        raise Failure(msg)


def say(*a):
    print(*a, flush=True)


# ------------------------------------------------------------------ package files
def check_manifest(root):
    path = os.path.join(root, 'MANIFEST.sha256')
    need(os.path.isfile(path), 'MANIFEST.sha256 is missing')
    want = {}
    for l in open(path, encoding='utf-8'):
        m = re.fullmatch(r'([0-9a-f]{64})  (\S.*)\n', l)
        need(m, 'manifest: malformed line %r' % l)
        need(m[2] not in want, 'manifest: %s is listed twice' % m[2])
        want[m[2]] = m[1]
    links = package_links(root)
    need(not links, 'manifest: %s is a link' % ', '.join(links))
    have = package_files(root)
    need(set(have) == set(want), 'manifest: missing files %s, unlisted files %s'
         % (sorted(set(want) - set(have)), sorted(set(have) - set(want))))
    for p in have:
        q = os.path.join(root, p)
        need(os.path.isfile(q), 'manifest: %s is not a regular file' % p)
        need(sha256(q) == want[p], 'manifest: %s was altered' % p)
    return len(have)


def program_files(root):
    """programs, tests, records and graphs: everything except texts, manifest and logs"""
    return [p for p in package_files(root)
            if p == 'verify_all.sh' or p.split('/')[0] in ('tools', 'tests', 'first_proof', 'second_proof', 'graph')]


# ------------------------------------------------------------- the 11-vertex graph
def read_graph(path):
    rows = [l.split() for l in open(path) if l.strip()]
    need(rows and len(rows[0]) == 1, 'graph: first line must be the number of vertices')
    n = int(rows[0][0])
    edges = {}
    for t in rows[1:]:
        need(len(t) == 3, 'graph: malformed line')
        u, v, c = map(int, t)
        need(0 <= u < n and 0 <= v < n and u != v and c in (1, 2), 'graph: bad edge %s' % t)
        key = (min(u, v), max(u, v))
        need(key not in edges, 'graph: edge %s is listed twice' % (key,))
        edges[key] = c
    return n, edges


def count_majority_maps(n, edges):
    """number of maps V -> {0,1,2} that are majority partitions (direct from the definition)"""
    nb = [[[u for u in range(n) if edges.get((min(u, v), max(u, v))) == c] for c in (1, 2)]
          for v in range(n)]
    good = 0
    for p in product(range(3), repeat=n):
        for v in range(n):
            i = p[v]
            a, b = nb[v]
            if (2 * sum(p[u] == i for u in a) > len(a)) or (2 * sum(p[u] == i for u in b) > len(b)):
                break
        else:
            good += 1
    return good


def check_graph(path, enumerator):
    n, edges = read_graph(path)
    need(n == 11, 'graph: 11 vertices expected, found %d' % n)
    need(count_majority_maps(n, edges) == 0, 'graph: a majority 3-partition exists')
    out = run([enumerator, path])
    need(out.returncode == 0 and out.stdout ==
         'n=11 edges=%d maps=%d majority=0\n' % (len(edges), 3 ** 11),
         'graph: the second enumeration disagrees: %r' % out.stdout)
    return len(edges)


def other_bad_graphs(root):
    """further graphs on 11 vertices without a majority 3-partition"""
    d = os.path.join(root, 'graph')
    return [os.path.join(d, x) for x in sorted(os.listdir(d)) if x.startswith('bad11_')]


def check_near_miss(path):
    n, edges = read_graph(path)
    need(n == 10 and count_majority_maps(n, edges) == 6, 'graph10: not exactly one majority 3-partition')


# ------------------------------------------------------------------ list of cases
def first_roots():
    """The case list of the first proof, derived here from the lemmas (paper, Sections 4-7)."""
    out = ['triple:7']                                # Lemma 4
    for n in (10, 9, 8, 7):
        for a in range(3, n + 1):                     # a >= 3 by Lemma 4
            for b in range(0, a + 1):                 # b <= a, since a is the maximum
                c = n - a - b
                if c < 2:                             # the rest C is bad, so it has >= 2 vertices
                    continue
                if b < (3 if n - a >= 7 else 2 if n - a >= 4 else 1):   # Lemmas 4 and 5
                    continue
                if n == 10 and a == 3:                # Section 6
                    continue
                kind = 'abrD' if n == 10 and a == 4 and b >= 3 else 'abr'
                out += ['%s:%d:%d,%d,%d' % (kind, n, a, b, r) for r in range(1, c)]
    out += ['cell:10:%d' % m for m in (1, 2, 3)]
    for b in (0, 1):                                  # Section 7: |E_1| and |E_2| are even
        for p in range(11):
            for q in range(p + 1):
                if b + p + q <= 10 and (b + p) % 2 == 0 and (b + q) % 2 == 0:
                    out.append('low:10:%d,%d,%d' % (b, p, q))
    return out


def matrix_orbit(t):
    orbit, todo = {t}, [t]
    while todo:
        a, b, c, d = todo.pop()
        for s in ((c, d, a, b), (b, a, d, c), (a, c, b, d)):
            if s not in orbit:
                orbit.add(s)
                todo.append(s)
    return orbit


def second_roots(n):
    """One matrix from every orbit of 2x2 matrices of positive integers with sum n."""
    left = {t for t in product(range(1, n), repeat=4) if sum(t) == n}
    out = []
    for t in encode2.ORDER[n]:
        need(matrix_orbit(t) <= left, 'root matrices of order %d overlap' % n)
        left -= matrix_orbit(t)
        out.append('mat:%d:%d,%d,%d,%d' % ((n,) + t))
    need(not left, 'root matrices of order %d do not cover everything' % n)
    return out


def build1(root):
    return good_triple.text() if root == 'triple:7' else encode.build(root).text()


def build2(root):
    return encode2.build(root).text()


# --------------------------------------------------------------- records and trees
def strict_object(pairs):
    d = dict(pairs)
    need(len(d) == len(pairs), 'record with a repeated key')
    return d


def is_int(x):
    return type(x) is int


def load_records(path, with_proof_hash):
    """(root, path) -> record.  Every line must be one well-formed leaf or split."""
    leaf = {'root', 'path', 'cnf_sha256', 'proof_bytes', 'solve_seconds'} | ({'proof_sha256'} if with_proof_hash else set())
    need(os.path.isfile(path), '%s is missing' % path)
    R = OrderedDict()
    for i, l in enumerate(open(path, encoding='utf-8'), 1):
        where = '%s line %d' % (os.path.basename(path), i)
        try:
            r = json.loads(l, object_pairs_hook=strict_object)
        except ValueError:
            raise Failure(where + ': not JSON')
        need(type(r) is dict and set(r) in (leaf, {'root', 'path', 'split'}), where + ': wrong fields')
        need(type(r['root']) is str and type(r['path']) is list and all(is_int(x) and x != 0 for x in r['path']), where + ': bad path')
        for k in ('cnf_sha256', 'proof_sha256'):
            need(k not in r or (type(r[k]) is str and re.fullmatch('[0-9a-f]{64}', r[k])), where + ': bad hash')
        need('split' not in r or (is_int(r['split']) and r['split'] > 0), where + ': bad split')
        need('split' in r or (is_int(r['proof_bytes']) and r['proof_bytes'] > 0 and number(r['solve_seconds'])), where + ': bad size or time')
        key = (r['root'], tuple(r['path']))
        need(key not in R, where + ': duplicate record %s %s' % key)
        R[key] = r
    return R


TREES_HEAD = 'split trees, version 1\n'


def number(x):
    return type(x) in (int, float) and math.isfinite(x) and x >= 0


def load_trees(path):
    """Compact records: (records as in load_records, cases stated to be open).

    The first line is TREES_HEAD.  Then, for each case, either the line 'open ROOT', or the line
    'case ROOT' and the nodes of its tree, one line each, every node before its children:
      S y                    split on the variable y; first the part with y false, then with y true
      L SHA256 BYTES SECONDS leaf: hash of its formula, size of its proof, time of the solver
    The path of a node is not written, it follows from the position."""
    name = os.path.basename(path)
    need(os.path.isfile(path), '%s is missing' % path)
    R, opened, root, todo = OrderedDict(), [], None, []
    with open(path, encoding='utf-8', newline='') as f:
        need(f.readline() == TREES_HEAD, name + ': wrong first line')
        for i, l in enumerate(f, 2):
            where = '%s line %d' % (name, i)
            m = re.fullmatch(r'(case|open) ([a-z]+:[0-9:,]+)\n', l)
            if m:
                need(not todo, where + ': missing case: the tree of %s is not complete' % root)
                need((m[2], ()) not in R and m[2] not in opened, where + ': case %s is listed twice' % m[2])
                if m[1] == 'open':
                    opened.append(m[2])
                else:
                    root, todo = m[2], [()]
                continue
            s = re.fullmatch(r'S ([1-9][0-9]{0,8})\n', l)
            t = re.fullmatch(r'L ([0-9a-f]{64}) ([1-9][0-9]{0,14}) ([0-9]{1,9}\.[0-9]{2})\n', l)
            need(s or t, where + ': malformed line')
            need(todo, where + ': the line does not belong to any tree')
            p = todo.pop()
            if s:
                y = int(s[1])
                R[root, p] = dict(root=root, path=list(p), split=y)
                todo += [p + (y,), p + (-y,)]
            else:
                R[root, p] = dict(root=root, path=list(p), cnf_sha256=t[1], proof_bytes=int(t[2]), solve_seconds=float(t[3]))
    need(not todo, name + ': missing case: the tree of %s is not complete' % root)
    return R, opened


def second_order_10(root):
    """(records, closed cases, open cases) of the second proof at order 10; together all 16 matrices"""
    R, opened = load_trees(os.path.join(root, 'second_proof', 'trees_10.txt'))
    want = second_roots(10)
    need(set(opened) <= set(want), 'open cases that are not in the list: %s' % sorted(set(opened) - set(want)))
    return R, [r for r in want if r not in opened], [r for r in want if r in opened]


def walk(R, roots):
    """Walk every tree from its root.  Returns root -> list of leaf records.
    A node must be a leaf, or a split with both children.  Nothing may be left over."""
    need(len(set(roots)) == len(roots), 'case list with a repetition')
    stray = {k[0] for k in R} - set(roots)
    need(not stray, 'records of unknown cases: %s' % sorted(stray))
    used, leaves = 0, OrderedDict()
    for root in roots:
        leaves[root] = []
        todo = [()]
        while todo:
            p = todo.pop()
            r = R.get((root, p))
            need(r is not None, 'missing case: %s %s' % (root, list(p)))
            used += 1
            if 'split' in r:
                need(r['split'] not in map(abs, p), 'split on a decided variable: %s %s' % (root, list(p)))
                todo += [p + (-r['split'],), p + (r['split'],)]
            else:
                leaves[root].append(r)
    need(used == len(R), '%d records do not belong to any tree' % (len(R) - used))
    return leaves


class Bases:
    """formulas of the roots, generated on demand and kept while in use"""
    def __init__(self, build, keep=4):
        self.build, self.keep, self.memo, self.lock = build, keep, OrderedDict(), threading.Lock()

    def get(self, root):
        with self.lock:
            if root not in self.memo:
                head, body = self.build(root).split(b'\n', 1)
                m = re.fullmatch(rb'p cnf (\d+) (\d+)', head)
                need(m, 'formula of %s has no header' % root)
                self.memo[root] = (int(m[1]), int(m[2]), body, {})
                while len(self.memo) > self.keep:
                    self.memo.popitem(last=False)
            self.memo.move_to_end(root)
            return self.memo[root]

    def leaf(self, root, path):
        """(head, body, tail) of the leaf formula and its SHA-256"""
        nv, nc, body, hashes = self.get(root)
        need(all(1 <= abs(x) <= nv for x in path), 'path outside the formula: %s %s' % (root, path))
        head = b'p cnf %d %d\n' % (nv, nc + len(path))
        tail = b''.join(b'%d 0\n' % x for x in path)
        h = hashes.get(len(path))
        if h is None:
            h = hashlib.sha256(head)
            h.update(body)
            hashes[len(path)] = h
        h = h.copy()
        h.update(tail)
        return (head, body, tail), h.hexdigest()


def audit(name, R, roots, build):
    """Coverage audit: the trees are complete and every leaf formula is the regenerated one."""
    leaves = walk(R, roots)
    bases = Bases(build, keep=1)
    total = 0
    for root in roots:
        for r in leaves[root]:
            _, h = bases.leaf(root, r['path'])
            need(h == r['cnf_sha256'], '%s: altered case, formula hash differs: %s %s' % (name, root, r['path']))
        total += len(leaves[root])
    say('  %s: %d cases, %d leaves, no case missing, all formulas regenerated and equal by SHA-256' % (name, len(roots), total))
    return leaves


# ----------------------------------------------------------------- solving leaves
def run(cmd):
    return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, universal_newlines=True, errors='replace')


class Tools:
    def __init__(self, bin_dir, scratch, need_solver=True):
        self.scratch = scratch
        self.enumerator = os.path.join(bin_dir, 'enumerate_graph')
        self.small = os.path.join(bin_dir, 'small_orders')
        self.check = os.path.join(bin_dir, 'lrat_check')
        for p in (self.enumerator, self.small, self.check):
            need(os.access(p, os.X_OK), 'program %s was not built' % p)
        self.cadical = shutil.which(os.environ.get('CADICAL', 'cadical'))
        self.external = shutil.which(os.environ.get('LRAT_CHECK', 'lrat-check'))
        need(self.external or 'LRAT_CHECK' not in os.environ, 'LRAT_CHECK is set, but %r is not a program' % os.environ.get('LRAT_CHECK'))
        if need_solver:
            need(self.cadical, 'the SAT solver cadical was not found (set CADICAL)')
            self.version = run([self.cadical, '--version']).stdout.strip()


def accepted(tools, cnf, proof):
    """the proof must be accepted by our checker, and by lrat-check when it is installed"""
    q = run([tools.check, cnf, proof])
    need(q.returncode == 0 and re.fullmatch(r'ACCEPT \d+ steps\n', q.stdout), 'proof refused by lrat_check: %r' % q.stdout[-200:])
    if tools.external:
        q = run([tools.external, cnf, proof])
        lines = [l.strip() for l in q.stdout.replace('\r', '\n').split('\n')]
        need(q.returncode == 0 and 'c VERIFIED' in lines, 'proof refused by lrat-check: %r' % q.stdout[-200:])


def regular(path):
    """an ordinary file, not a link"""
    try:
        return stat.S_ISREG(os.lstat(path).st_mode)
    except OSError:
        return False


def copy_and_hash(src, dst):
    h = hashlib.sha256()
    with open(src, 'rb') as f, open(dst, 'xb') as g:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
            g.write(b)
    return h.hexdigest()


def solve_leaf(tools, bases, r):
    """Solve one leaf and have the proof checked.

    The solver can write to its own folder, so nothing in that folder is given to the checkers.
    After the solver has ended, the formula is written again from memory into a new folder with a
    random name, which the solver was never told, and the proof is copied there.  Both checkers
    read these two files, and the recorded hashes are the hashes of these two files."""
    parts, h = bases.leaf(r['root'], r['path'])
    need(h == r['cnf_sha256'], 'altered case, formula hash differs: %s %s' % (r['root'], r['path']))
    where = '%s %s' % (r['root'], r['path'])
    d, e = tempfile.mkdtemp(dir=tools.scratch), None
    try:
        cnf, proof = os.path.join(d, 'f.cnf'), os.path.join(d, 'f.lrat')
        with open(cnf, 'wb') as f:
            f.writelines(parts)
        need(sha256(cnf) == h, 'formula was not written correctly')
        t = time.time()
        q = run([tools.cadical, '-q', '-n', '--lrat', '--no-binary', cnf, proof])
        t = time.time() - t
        need(q.returncode == 20, 'solver did not report UNSAT (exit code %d): %s' % (q.returncode, where))
        need(regular(cnf) and sha256(cnf) == h, 'the solver changed its input file: ' + where)
        need(regular(proof), 'no proof was written: ' + where)
        e = tempfile.mkdtemp(prefix='maj3_check_')
        cnf, copy = os.path.join(e, 'formula.cnf'), os.path.join(e, 'proof.lrat')
        ph = copy_and_hash(proof, copy)
        os.remove(proof)                              # only one copy on the disk while checking
        with open(cnf, 'xb') as f:
            f.writelines(parts)
        need(sha256(cnf) == h, 'formula was not written correctly for the checkers')
        accepted(tools, cnf, copy)
        need(sha256(cnf) == h and sha256(copy) == ph, 'formula or proof changed during the check: ' + where)
        return dict(root=r['root'], path=r['path'], cnf_sha256=h, proof_sha256=ph, seconds=round(t, 2),
                    same_proof=None if 'proof_sha256' not in r else ph == r['proof_sha256'])
    finally:
        shutil.rmtree(d, ignore_errors=True)
        if e:
            shutil.rmtree(e, ignore_errors=True)


LOG_FIELDS = {'root', 'path', 'cnf_sha256', 'proof_sha256', 'seconds', 'same_proof'}


def read_leaf_log(path):
    """The leaf list written by a full run.  Only its form is checked: a log is trusted, not proved."""
    done = {}
    with open(path, encoding='utf-8') as f:
        for i, l in enumerate(f, 1):
            where = 'log line %d' % i
            try:
                x = json.loads(l, object_pairs_hook=strict_object)
            except ValueError:
                raise Failure(where + ': not JSON')
            need(type(x) is dict and set(x) == LOG_FIELDS, where + ': not a line written by a full run')
            need(type(x['root']) is str and type(x['path']) is list and all(is_int(y) and y != 0 for y in x['path']), where + ': bad path')
            need(all(type(x[k]) is str and re.fullmatch('[0-9a-f]{64}', x[k]) for k in ('cnf_sha256', 'proof_sha256')), where + ': bad hash')
            need(number(x['seconds']) and (x['same_proof'] is None or type(x['same_proof']) is bool), where + ': bad value')
            key = (x['root'], tuple(x['path']))
            need(key not in done, where + ': leaf listed twice')
            done[key] = x
    return done


def resumed_leaves(log, items):
    """The leaves of an earlier log.  Each must be a leaf of this run with the same formula hash;
    otherwise the log belongs to other records, and nothing is solved or written."""
    done = read_leaf_log(log)
    want = {(r['root'], tuple(r['path'])): r['cnf_sha256'] for _, r in items}
    for i, (k, x) in enumerate(done.items(), 1):
        need(k in want, 'log line %d: %s %s is not a leaf of this run; use a new log file' % (i, k[0], list(k[1])))
        need(x['cnf_sha256'] == want[k], 'log line %d: %s %s has another formula hash; use a new log file' % (i, k[0], list(k[1])))
    return set(done)


def solve_all(name, tools, items, jobs, log=None, done=frozenset()):
    """items: list of (Bases, record).  Every one is solved now, unless it is in done."""
    t0 = time.time()
    todo = [(b, r) for b, r in items if (r['root'], tuple(r['path'])) not in done]
    old = len(items) - len(todo)
    if old:
        say('  %s: %d leaves are taken from the log of an earlier run, not solved now' % (name, old))
    out = open(log, 'a') if log else None
    finished, futures = set(), []
    same = 0
    ex = ThreadPoolExecutor(jobs)
    try:
        futures = [ex.submit(solve_leaf, tools, b, r) for b, r in todo]
        for i, f in enumerate(as_completed(futures), 1):
            x = f.result()
            key = (x['root'], tuple(x['path']))
            need(key not in finished, 'leaf solved twice')
            finished.add(key)
            same += x['same_proof'] is True
            if out:
                out.write(json.dumps(x) + '\n')
                out.flush()
            if i % 50 == 0:
                say('    %s: %d of %d solved, %.0f s' % (name, i, len(todo), time.time() - t0))
    finally:
        for f in futures:
            f.cancel()
        ex.shutdown(wait=True)
        if out:
            out.close()
    need(len(finished) == len(todo), 'some leaves were not solved')
    say('  %s: %d of %d leaves solved now, all UNSAT with an accepted proof, %.0f s%s'
        % (name, len(finished), len(items), time.time() - t0,
           '; %d proofs identical to the recorded ones' % same if any('proof_sha256' in r for _, r in items) else ''))
    return len(finished), old


# ---------------------------------------------------------------- positive control
def read_model(output, *clauses):
    """the true literals in the output of the solver, if they satisfy every clause"""
    true = {int(x) for l in output.split('\n') if l.startswith('v') for x in l[1:].split()} - {0}
    need(not any(-x in true for x in true) and all(any(x in true for x in c) for cl in clauses for c in cl),
         'the assignment of the solver is wrong')
    return true


def has_model(cadical, F, path):
    """Is F satisfiable?  A positive answer counts only if the assignment satisfies every clause."""
    with open(path, 'wb') as f:
        f.write(F.text())
    q = run([cadical, '-q', path])
    if q.returncode == 20:
        return False
    need(q.returncode == 10, 'the solver gave no answer (exit code %d)' % q.returncode)
    read_model(q.stdout, F.cl)
    return True


def positive_control(tools):
    """At order 11 the formula of a case must be satisfiable when a bad graph is in the case.
    This would expose an encoder that excludes real graphs."""
    F = encode.build('abr:11:5,4,1')
    p = os.path.join(tools.scratch, 'control.cnf')
    units = []
    with open(os.path.join(ROOT, 'graph', 'graph11_case.txt')) as f:
        rows = [tuple(map(int, l.split())) for l in f if l.strip()][1:]
    edges = {(u, v): c for u, v, c in rows}
    need(len(edges) == len(rows) and all(0 <= u < v < 11 for u, v in edges), 'control graph is malformed')
    need(count_majority_maps(11, edges) == 0, 'control graph is not bad')
    for u, v in F.pairs:
        for c in (0, 1):
            units.append((1 if edges.get((u, v)) == c + 1 else -1) * F.x(u, v, c))
    F.cl += [[u] for u in units]
    need(has_model(tools.cadical, F, p), 'positive control: the encoder rejects a real bad graph')
    say('  the case formula (5,4,1) of order 11 accepts the 11-vertex graph')


def full_check_text(open10, solved10):
    """the last lines of a full run"""
    a = 'Second proof: every leaf of orders 7-9 was refuted in the same way. '
    if solved10:
        b = 'Order 10: every leaf of %s was refuted too' % ('all 16 matrices' if not open10 else 'the %d closed matrices' % (16 - len(open10)))
    else:
        b = 'Order 10: coverage and formula hashes checked, leaves not solved in this run'
    return ['First proof: every leaf of orders 7-10 was refuted with an accepted proof, so N >= 10; with the graph, N = 10',
            '(given the hand proofs in the paper and the correctness of the encoder).',
            a + b + ('.' if not open10 else '; open: %s.' % ' '.join(open10))]


# --------------------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mode', choices=('quick', 'full'), required=True)
    ap.add_argument('--bin', required=True, help='folder with the compiled programs')
    ap.add_argument('--jobs', type=int, default=2)
    ap.add_argument('--sample', type=int, default=8, help='quick mode: leaves per proof')
    ap.add_argument('--seed', type=int)
    ap.add_argument('--second-order-10', action='store_true', help='full mode: also every leaf of the second proof at order 10 (days)')
    ap.add_argument('--log', help='full mode: write one line per solved leaf')
    ap.add_argument('--resume', action='store_true', help='full mode: trust the leaves in --log and solve the others')
    o = ap.parse_args()
    need(o.jobs >= 1 and o.sample >= 1, 'bad option')
    need(o.mode == 'full' or not (o.log or o.resume or o.second_order_10), 'option only for full mode')
    need(not o.resume or o.log, '--resume needs --log')
    need(o.resume or not o.log or not os.path.exists(o.log), 'the log file exists already; use another name, or --resume')
    t0 = time.time()
    say('started %s' % time.strftime('%Y-%m-%d %H:%M UTC', time.gmtime()))
    scratch = tempfile.mkdtemp(prefix='maj3_')
    try:
        tools = Tools(o.bin, scratch)
        say('mode %s; solver CaDiCaL %s; proof checkers: lrat_check (in this package)%s'
            % (o.mode, tools.version, ', lrat-check (installed)' if tools.external else '; lrat-check is not installed'))
        say('1. Files')
        say('  %d files agree with MANIFEST.sha256' % check_manifest(ROOT))
        if o.mode == 'full':
            say('  SHA-256 of the programs, tests, records and graphs of this run:')
            for p in program_files(ROOT):
                say('  %s  %s' % (sha256(os.path.join(ROOT, p)), p))
        say('2. Upper bound: the 11-vertex graph')
        m = check_graph(os.path.join(ROOT, 'graph', 'graph11.txt'), tools.enumerator)
        say('  %d edges; none of the 177147 maps to three classes is a majority partition (two programs)' % m)
        more = other_bad_graphs(ROOT)
        m = [check_graph(p, tools.enumerator) for p in more]
        say('  %d further graphs on 11 vertices, with %d to %d edges: the same result' % (len(m), min(m), max(m)))
        check_near_miss(os.path.join(ROOT, 'graph', 'graph10.txt'))
        say('  the graph on 10 vertices in graph10.txt has exactly one majority 3-partition, up to the names of the classes')
        say('3. Orders 1 to 6, by enumeration of all graphs')
        for n in range(1, 7):
            q = run([tools.small, str(n)])
            need(q.returncode == 0 and q.stdout == 'n=%d graphs=%d without_majority_3_partition=0\n'
                 % (n, 3 ** (n * (n - 1) // 2)), 'order %d: %r' % (n, q.stdout))
        say('  every graph has a majority 3-partition')
        say('4. Positive control of the encoder')
        positive_control(tools)
        say('5. Coverage audit')
        r1 = first_roots()
        L1 = audit('first proof, orders 7-10', load_records(os.path.join(ROOT, 'first_proof', 'leaves.jsonl'), True), r1, build1)
        r2 = ['all:7', 'all:8'] + second_roots(9)
        L2 = audit('second proof, orders 7-9', load_records(os.path.join(ROOT, 'second_proof', 'leaves_7_to_9.jsonl'), False), r2, build2)
        R3, r3, open10 = second_order_10(ROOT)
        name10 = 'second proof, order 10' + (', NOT COMPLETE' if open10 else '')
        L3 = audit(name10, R3, r3, build2)
        say('  second proof, order 10: %d of %d matrices are closed; open: %s' % (len(r3), len(r3) + len(open10), ' '.join(open10) or 'none'))
        b1, b2 = Bases(build1), Bases(build2)
        groups = [('first proof', [(b1, r) for c in r1 for r in L1[c]]),
                  ('second proof, orders 7-9', [(b2, r) for c in r2 for r in L2[c]]),
                  (name10, [(b2, r) for c in r3 for r in L3[c]])]
        if o.mode == 'quick':
            seed = random.SystemRandom().randrange(10 ** 9) if o.seed is None else o.seed
            say('6. Random sample of leaves, seed %d' % seed)
            rng = random.Random(seed)
            for name, items in groups:
                k = min(o.sample if name == 'first proof' else (o.sample + 1) // 2, len(items))
                solve_all(name, tools, rng.sample(items, k), o.jobs)
            say('QUICK CHECK PASSED in %.0f s.' % (time.time() - t0))
            say('This checked the upper bound N <= 10 completely, and orders 1-6 completely. For orders 7-10 it')
            say('checked that no case is missing and solved a sample; the other leaves rest on the shipped records.')
        else:
            say('6. All leaves')
            new = old = 0
            groups = groups[:3 if o.second_order_10 else 2]
            done = resumed_leaves(o.log, [x for _, items in groups for x in items]) if o.resume and os.path.exists(o.log) else set()
            for name, items in groups:
                n, k = solve_all(name, tools, items, o.jobs, o.log, done)
                new, old = new + n, old + k
            if o.log:
                say('  leaf list: %d lines, sha256 %s' % (len(read_leaf_log(o.log)), sha256(o.log)))
            if o.resume:
                say('RESUMED RUN FINISHED in %.0f s. This is NOT a full check.' % (time.time() - t0))
                say('%d leaves were solved now with an accepted proof. %d leaves were taken from the log of an earlier run;' % (new, old))
                say('nothing here shows that they were ever solved. The result is only as good as that log.')
                return 3
            say('FULL CHECK PASSED in %.0f s.' % (time.time() - t0))
            for l in full_check_text(open10, o.second_order_10):
                say(l)
        return 0
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (Failure, encode.CaseError, encode2.RootError, OSError, ValueError) as e:
        say('FAILED: %s' % e)
        sys.exit(1)
    except KeyboardInterrupt:
        say('FAILED: interrupted')
        sys.exit(1)
