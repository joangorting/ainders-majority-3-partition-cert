#!/usr/bin/env python3
"""Two-way test of the formulas of Section 6 (cell matrices M1, M2, M3).  Needs cadical.

No graph is known in which every set of 4 vertices is bad, so the complete formula accepts no
known graph.  This test therefore keeps the demand "S is bad" only for the 4-sets S that really
are bad in the graph at hand, and keeps every other clause.  Three descriptions of the same
conditions are compared:
  D  a direct evaluation of the definitions on a graph (no formula),
  T  a second formula, written for this test, whose auxiliary variables are defined in both
     directions; it contains no order of the vertices and no choice of colours,
  E  the formula of first_proof/encode.py.
Direction 1 (is a clause of E too strong?): graphs from T satisfy D, and with the names chosen
  as the paper prescribes they must be accepted by E.
Direction 2 (is a clause of E missing?): graphs accepted by E, with random 4-sets demanded to be
  bad, must satisfy D, and the demanded 4-sets must be bad.
In each case the full formula must reject the graph if some 4-set is good.  Finally E is damaged
in several ways on purpose, and the test must notice each damage.
Usage: test_cells.py [--count K] [--seed S] [M ...]      (default: 40 graphs per direction, M = 1 2 3)
"""
import argparse
import os
import random
import shutil
import sys
import tempfile
from collections import Counter
from itertools import combinations

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for d in ('tools', 'first_proof', 'tests'):
    sys.path.insert(0, os.path.join(ROOT, d))
import encode          # noqa: E402
import verify          # noqa: E402
import test_encoder    # noqa: E402

need = verify.need
CADICAL = test_encoder.CADICAL
N = 10
PAIRS = list(combinations(range(N), 2))
FOURS = list(combinations(range(N), 4))
SEVENS = list(combinations(range(N), 7))
MATRIX = {1: ((3, 3), (3, 1)), 2: ((3, 3), (2, 2)), 3: ((3, 2), (2, 3))}
# cells (row, column) in the order of the vertex names used by encode.py
PLACE = {1: ((0, 0), (0, 1), (1, 0), (1, 1)), 2: ((0, 0), (0, 1), (1, 0), (1, 1)), 3: ((0, 0), (1, 1), (0, 1), (1, 0))}


def layout(m):
    """rows, columns and cells as vertex lists"""
    cell, k = {}, 0
    for i, j in PLACE[m]:
        cell[i, j] = list(range(k, k + MATRIX[m][i][j]))
        k += MATRIX[m][i][j]
    return ([cell[i, 0] + cell[i, 1] for i in (0, 1)], [cell[0, j] + cell[1, j] for j in (0, 1)], [cell[p] for p in PLACE[m]])


# --------------------------------------------------------------- D: the definitions
def is_c_good(g, S, c):
    return all(2 * sum(g[v][u] == c for u in S) <= g[v].count(c) for v in S)


def is_bad(g, S):
    return not (is_c_good(g, S, 1) and is_c_good(g, S, 2))


def violated(g, m):
    """first condition of Section 6 that fails, apart from 'every 4-set is bad'; None if all hold"""
    rows, cols, _ = layout(m)
    for c in (1, 2):
        even = [v for v in range(N) if g[v].count(c) % 2 == 0]
        if any(g[u][v] != 3 - c for u, v in combinations(even, 2)):
            return 'parity normal form'
        if any(not is_c_good(g, S, c) for S in (rows, cols)[c - 1]):
            return 'rows and columns'
        if any(is_c_good(g, S, c) for S in SEVENS):
            return 'sets of 7'
    if any(N - r.count(0) < 3 for r in g):
        return 'total degree'
    if all(r.count(c) < 4 for r in g for c in (1, 2)):
        return 'some colour degree at least 4'
    return None


# ------------------------------------------------------------- T: the second formula
class Second:
    def __init__(self, m):
        self.nv, self.cl, self.memo = 0, [], {}
        self.e = {}
        for u, v in PAIRS:
            for c in (1, 2):
                self.e[u, v, c] = self.e[v, u, c] = self.new()
            self.cl.append([-self.e[u, v, 1], -self.e[u, v, 2]])
        rows, cols, _ = layout(m)
        for c in (1, 2):
            for u, v in PAIRS:                        # both even => joined in the other colour
                self.cl.append([self.odd(u, c), self.odd(v, c), self.e[u, v, 3 - c]])
            for S in (rows, cols)[c - 1]:
                self.cl += [[-self.many(v, c, S)] for v in S]
            for S in SEVENS:
                self.cl.append([self.many(v, c, S) for v in S])
        for v in range(N):
            for k in range(3):                        # not (d_1 <= k and d_2 <= 2 - k)
                self.cl.append([self.count(v, 1, range(N), k + 1), self.count(v, 2, range(N), 3 - k)])
        self.cl.append([self.count(v, c, range(N), 4) for v in range(N) for c in (1, 2)])

    def new(self):
        self.nv += 1
        return self.nv

    def define(self, key, make):
        if key not in self.memo:
            self.memo[key] = None
            self.memo[key] = make()
        return self.memo[key]

    def true(self):
        def make():
            t = self.new()
            self.cl.append([t])
            return t
        return self.define('true', make)

    def both(self, a, b):                             # t <=> a and b
        t = self.new()
        self.cl += [[-t, a], [-t, b], [t, -a, -b]]
        return t

    def either(self, L):                              # t <=> some literal of L
        t = self.new()
        self.cl += [[-t] + L] + [[t, -a] for a in L]
        return t

    def count(self, v, c, S, j):
        """literal, true exactly if v has at least j colour-c neighbours in S"""
        S = tuple(u for u in S if u != v)
        if j <= 0:
            return self.true()
        if len(S) < j:
            return -self.true()
        return self.define(('count', v, c, S, j), lambda: self.either([
            self.count(v, c, S[1:], j), self.both(self.e[v, S[0], c], self.count(v, c, S[1:], j - 1))]))

    def odd(self, v, c):
        def make():
            t = -self.true()
            for u in range(N):
                if u != v:
                    a, b, t = t, self.e[v, u, c], self.new()
                    self.cl += [[-t, a, b], [-t, -a, -b], [t, -a, b], [t, a, -b]]
            return t
        return self.define(('odd', v, c), make)

    def many(self, v, c, S):
        """literal, true exactly if more than half of the colour-c edges at v go to S"""
        S = tuple(u for u in S if u != v)
        return self.define(('many', v, c, S), lambda: self.either([
            self.both(self.count(v, c, S, j), -self.count(v, c, range(N), 2 * j)) for j in range(1, len(S) + 1)]))


# ------------------------------------------------------ E: the formula of encode.py
class Taken:
    """The formula of encode.py for one matrix, with the clauses about sets of 4 kept apart."""
    def __init__(self, m, damage=None):
        self.four = []                                # (S, colour or None, clause)
        taken = self

        class Recorder(encode.Formula):
            def bad_variables(self, mx, good_sets, **kw):
                need(mx == 4, 'sets of 4 expected')
                super().bad_variables(mx, good_sets, **kw)
                unit = {self.B[S]: S for S in FOURS}
                taken.four += [(unit[c[0]], None, c) for c in self.cl if len(c) == 1 and c[0] in unit]
                self.cl = [c for c in self.cl if not (len(c) == 1 and c[0] in unit)]

            def c_bad(self, S, c):
                if len(S) == 4:
                    taken.four.append((S, c + 1, self.over_list(S, (c,))))
                else:
                    super().c_bad(S, c)
        original = encode.Formula
        try:
            encode.Formula = damage(Recorder) if damage else Recorder
            F = self.F = encode.case_cell(m)
        finally:
            encode.Formula = original
        self.nv, self.cl = F.nv, F.cl
        self.e = {(u, v, c): F.x(u, v, c - 1) for u in range(N) for v in range(N) if u != v for c in (1, 2)}
        if damage is None:
            full = encode.build('cell:10:%d' % m)
            count = Counter(map(tuple, self.cl)) + Counter(tuple(c) for _, _, c in self.four)
            need(full.nv == self.nv and count == Counter(map(tuple, full.cl)), 'the clauses taken apart are not those of encode.py')
            need({S for S, c, _ in self.four if c is None} == set(FOURS), 'a set of 4 is not demanded to be bad')

    def demands(self, g):
        """the clauses about 4-sets that are really bad in g"""
        return [c for S, col, c in self.four if (is_bad(g, S) if col is None else not is_c_good(g, S, col))]


# ------------------------------------------------------------------------- solving
class Solver:
    def __init__(self, folder):
        self.path = os.path.join(folder, 't.cnf')
        self.body = {}

    def solve(self, F, extra, *options):
        """a set of true variables, None if unsatisfiable"""
        b = self.body.setdefault(id(F), (F, ''.join(' '.join(map(str, c)) + ' 0\n' for c in F.cl)))[1]
        with open(self.path, 'w') as f:
            f.write('p cnf %d %d\n' % (F.nv, len(F.cl) + len(extra)) + b + ''.join(' '.join(map(str, c)) + ' 0\n' for c in extra))
        q = verify.run([CADICAL, '-q', *options, self.path])
        need(q.returncode in (10, 20), 'solver failed')
        if q.returncode == 20:
            return None
        return verify.read_model(q.stdout, F.cl, extra)

    def random_graph(self, F, rng, demands=()):
        """a graph that satisfies F; random edges are prescribed and given up until one exists"""
        keys = [(u, v, c) for u, v in PAIRS for c in (1, 2)]
        pick = [[(1 if rng.random() < .45 else -1) * F.e[k]] for k in rng.sample(keys, rng.randint(0, 14))]
        if rng.random() < .4:                         # often a vertex of small total degree
            v, *rest = rng.sample(range(N), rng.choice((6, 7)))
            pick = [[-F.e[v, u, c]] for u in rest for c in (1, 2)] + pick
        demands = list(demands)
        while True:
            true = self.solve(F, pick + demands, '--seed=%d' % rng.randrange(10 ** 6))
            if true is not None:
                return [[next((c for c in (1, 2) if u != v and F.e[u, v, c] in true), 0) for v in range(N)] for u in range(N)], demands
            need(pick or demands, 'no graph satisfies the relaxed formula')
            pick, demands = pick[:len(pick) // 2], demands[:len(demands) // 2]


def edges_of(F, g):
    return [[(1 if g[u][v] == c else -1) * F.e[u, v, c]] for u, v in PAIRS for c in (1, 2)]


def named(g, m):
    """names as in the paper: choice of colours (M1, M3), of the 3-cells (M2, M3), then of the vertices"""
    cells = layout(m)[2]
    if m != 2 and sum(r.count(1) >= 4 for r in g) < sum(r.count(2) >= 4 for r in g):
        g = test_encoder.swap_colours(g)              # and transpose: the two cells off the diagonal change places
        a, b = PLACE[m].index((0, 1)), PLACE[m].index((1, 0))
        cells[a], cells[b] = cells[b], cells[a]
    h = test_encoder.order_groups(g, cells, test_encoder.key1, True)
    if m != 1 and (h[0].count(1), h[0].count(2)) < (h[3].count(1), h[3].count(2)):
        h = test_encoder.order_groups(h, [[3, 4, 5], [0, 1, 2], [8, 9], [6, 7]], test_encoder.key1, True)
    return h


def compare(m, E, T, solver, rng, count):
    """returns None, or the first disagreement"""
    seen, bad4 = set(), []
    full = [c for _, _, c in E.four]
    for _ in range(count):
        g, _ = solver.random_graph(T, rng)
        need(violated(g, m) is None, 'the second formula and the definitions disagree: %s' % violated(g, m))
        h = named(g, m)
        need(violated(h, m) is None, 'the new names leave the case')
        if solver.solve(E, edges_of(E, h) + E.demands(h)) is None:
            return 'a real graph is rejected'
        bad4.append(sum(is_bad(h, S) for S in FOURS))
        if bad4[-1] < len(FOURS) and solver.solve(E, edges_of(E, h) + full) is not None:
            return 'a graph with a good set of 4 vertices is accepted'
        seen.add(str(h))
        ask = [E.four[i] for i in rng.sample(range(len(E.four)), rng.randint(0, 60))]
        g, kept = solver.random_graph(E, rng, [c for _, _, c in ask])
        if violated(g, m):
            return 'a graph outside the case is accepted: ' + violated(g, m)
        for S, col, c in ask[:len(kept)]:
            if not (is_bad(g, S) if col is None else not is_c_good(g, S, col)):
                return 'a good set of 4 vertices passes as bad'
    return None if not seen else ('ok', len(seen), min(bad4), max(bad4))


# ------------------------------------------------------------- damage on purpose
def damages():
    def sets_of_6(C):                                 # too strong: also every 6-set is c-bad
        class D(C):
            def c_bad(self, S, c):
                super().c_bad(S, c)
                if len(S) == 7:
                    super().c_bad(S[:6], c)
        return D

    def few_sets_of_7(C):                             # too weak: colour 2 is forgotten
        class D(C):
            def c_bad(self, S, c):
                if len(S) == 4 or c == 0:
                    super().c_bad(S, c)
        return D

    def rows_columns(C):                              # rows and columns exchanged
        class D(C):
            def c_good(self, S, c, v=None):
                super().c_good(S, c if v is not None else 1 - c, v)
        return D

    def order(C):                                     # the order of the names reversed in the second half
        class D(C):
            def lex(self, p, q):
                super().lex(p, q)
                super().lex(q, p)
        return D

    def majority(C):                                  # 'more than half' replaced by 'at least half'
        class D(C):
            def over(self, v, c, S):
                key = (v, c, S)
                if key not in self.over_memo:
                    t = self.over_memo[key] = self.new()
                    for j in range(1, self.n // 2 + 1):
                        w = self.at_least(v, c, S, j)
                        self.add(*([-t, -self.ge(v, c, 2 * j - 1)] + ([] if w is False else [w])))
                return self.over_memo[key]
        return D

    def degree(C):                                    # total degree at least 4 instead of 3
        class D(C):
            def total_degree_3(self):
                for v in range(self.n):
                    for i in range(4):
                        self.add(self.ge(v, 0, i + 1), self.ge(v, 1, 4 - i))
        return D
    return [('every set of 6 is c-bad', sets_of_6), ('sets of 7 only for colour 1', few_sets_of_7), ('rows and columns exchanged', rows_columns),
            ('names forced to be equal', order), ('half instead of more than half', majority), ('total degree at least 4', degree)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--count', type=int, default=40)
    ap.add_argument('--seed', type=int, default=6)
    ap.add_argument('matrix', nargs='*', type=int)
    o = ap.parse_args()
    need(CADICAL, 'cadical was not found')
    need(set(o.matrix) <= {1, 2, 3} and o.count > 0, 'bad option')
    folder = tempfile.mkdtemp()
    try:
        for m in o.matrix or (1, 2, 3):
            rng, solver, T = random.Random(o.seed * 10 + m), Solver(folder), Second(m)
            r = compare(m, Taken(m), T, solver, rng, o.count)
            need(r[0] == 'ok', 'M%d: %s' % (m, r))
            print('M%d: %d graphs from the definitions accepted (%d different, %d to %d of the 210 sets of 4 bad); %d graphs accepted by the formula satisfy the definitions'
                  % (m, o.count, r[1], r[2], r[3], o.count), flush=True)
            for name, f in damages():
                r = compare(m, Taken(m, f), T, solver, rng, max(o.count, 40))
                need(r[0] != 'ok', 'M%d: the damage "%s" was not noticed' % (m, name))
                print('  damage noticed: %-32s [%s]' % (name, r), flush=True)
    finally:
        shutil.rmtree(folder)


if __name__ == '__main__':
    try:
        main()
    except verify.Failure as x:
        print('FAILED:', x)
        sys.exit(1)
    print('CELL TESTS PASSED')
