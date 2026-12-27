#!/usr/bin/env python3
"""Tests of the two formula programs on real graphs.  Needs cadical (or CADICAL=/path).

The formulas that are tested are those of the proof: for every graph the case name is looked up
in verify.first_roots() or verify.second_roots(), and the formula is built from that name.
No bad graph on 10 or fewer vertices exists, so a test graph always has majority 3-partitions.

First program.  Parts 'random' and 'low' take random graphs in normal form with total degrees >= 3,
part 'fixed' takes the graphs in tests/graphs_first.txt.  Each graph is placed in its case by a direct
evaluation of the definitions (not by the formula program).
  * Take away from the formula of the case exactly the clauses "this 3-partition is not a majority
    partition" for the majority 3-partitions of the graph.  Then the formula of the case must accept the graph, provided the
    graph satisfies Lemma 7 where the formula contains it (names abrD).
  * If the formula contains Lemma 7 and the graph violates it, the formula must still reject the
    graph, and must accept it when the clauses of Lemma 7 are left out as well (negative control).
  * The unchanged formula must reject the graph, since the graph is not bad.
Part 'triple'.  The formula of Lemma 4: random graphs on 7 vertices, without any condition.  Without the
clauses of the good triples of the graph the formula must accept it; with one of them it must not.
Part 'order11'.  Each of the bad graphs on 11 vertices in graph/ is put in normal form and placed
in its case; the unchanged formula of that case must accept it.  This case is not in the proof,
which ends at order 10, but it is written by the same program.
Second program.  Part 'second' substitutes graphs into the formulas of orders 7 to 10 (every
variable gets its true meaning).  The graphs have majority 3-partitions but satisfy all other
consequences of badness that the formulas use; exactly the clauses for their majority 3-partitions
must be false.  Part 'second11': the bad graph on 11 vertices must satisfy every clause of the
formula of its matrix, built for order 11 with a random order of the matrices.
A formula counts as satisfiable only if the solver's assignment satisfies every clause.
The formulas of Section 6 (cell matrices) are tested by test_cells.py.
Usage: test_encoder.py [random|low|fixed|triple|order11|second|second11 ...]      (default: all)
"""
import os
import random
import shutil
import subprocess
import sys
import tempfile
from itertools import combinations, product

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for d in ('tools', 'first_proof', 'second_proof'):
    sys.path.insert(0, os.path.join(ROOT, d))
import encode      # noqa: E402
import encode2     # noqa: E402
import good_triple # noqa: E402
import verify      # noqa: E402

need = verify.need
CADICAL = shutil.which(os.environ.get('CADICAL', 'cadical'))
ALL_PARTITIONS = encode.three_partitions


def pc(x):
    return bin(x).count('1')


def normal_form(g):
    """Lemma 1, step by step"""
    n = len(g)
    while True:
        for c, u, w in product((1, 2), range(n), range(n)):
            if u < w and g[u].count(c) % 2 == 0 and g[w].count(c) % 2 == 0 and g[u][w] != 3 - c:
                g[u][w] = g[w][u] = 0 if g[u][w] == c else c
                break
        else:
            return g


def neighbours(g):
    n = len(g)
    return [[sum(1 << u for u in range(n) if g[v][u] == c) for v in range(n)] for c in (1, 2)]


def good_tables(g):
    """for each colour: is S good for this colour?"""
    n, N = len(g), neighbours(g)
    return [[all(2 * pc(N[c][v] & S) <= pc(N[c][v]) for v in range(n) if S >> v & 1) for S in range(1 << n)] for c in (0, 1)]


def good_table(g):
    return [x and y for x, y in zip(*good_tables(g))]


def vertices(S):
    return [v for v in range(S.bit_length()) if S >> v & 1]


def relabel(g, order):
    return [[g[u][v] for v in order] for u in order]


def order_groups(g, groups, key, larger_first):
    """exchange two vertices of a group while this improves the order; returns the graph"""
    order = [v for q in groups for v in q]
    grp = [i for i, q in enumerate(groups) for _ in q]
    n = len(order)
    while True:
        h = relabel(g, order)
        for i, j in combinations(range(n), 2):
            if grp[i] == grp[j]:
                p, q = key(h, i, j), key(h, j, i)
                if (p < q) if larger_first else (p > q):
                    order[i], order[j] = order[j], order[i]
                    break
        else:
            return h


def key1(h, i, j):
    d = (h[i].count(1), h[i].count(2))
    return d, [(x == 1, x == 2) for k, x in enumerate(h[i]) if k not in (i, j)]


def key2(h, i, j):
    d = (h[i].count(1), h[i].count(2))
    return (d[0] % 2 == 0, d[1] % 2 == 0), d, [(x == 2, x == 1) for k, x in enumerate(h[i]) if k not in (i, j)]


def swap_colours(g):
    return [[(0, 2, 1)[x] for x in r] for r in g]


def place_abr(g):
    n, good, full = len(g), good_table(g), (1 << len(g)) - 1
    G = [S for S in range(1, 1 << n) if good[S]]
    a = max(map(pc, G))
    top = [S for S in G if pc(S) == a]
    b = max((pc(Y) for X in top for Y in G if not X & Y), default=0)
    best = None
    bad = sorted((S for S in range(1, 1 << n) if not good[S]), key=pc)
    for X in top:
        for Y in G:
            if pc(Y) == b and not X & Y:
                Z = next((S for S in bad if not S & (X | Y)), None)
                if Z is not None and (best is None or pc(Z) < pc(best[2])):
                    best = (X, Y, Z)
    if best is None or b == 0:
        return None
    X, Y, Z = best
    r, N = pc(Z) - 1, neighbours(g)
    stars = [(v, c) for v in vertices(Z) for c in (0, 1) if Z & ~(1 << v) & ~N[c][v] == 0 and pc(N[c][v]) < 2 * r]
    need(stars, 'Lemma 6 fails')
    v, c = stars[0]
    h = swap_colours(g) if c else g
    U, rest = Z & ~(1 << v), full & ~X & ~Y & ~Z
    if a == b and max((h[u].count(1), h[u].count(2)) for u in vertices(X)) < max((h[u].count(1), h[u].count(2)) for u in vertices(Y)):
        X, Y = Y, X
    return (n, a, b, r), [vertices(S) for S in (X, Y, 1 << v, U, rest)], h


def real_case(n, a, b, r):
    """the name of the case (a,b,r) in the case list of the proof"""
    names = [x for x in verify.first_roots() if x.startswith('abr') and x.split(':')[1:] == [str(n), '%d,%d,%d' % (a, b, r)]]
    need(len(names) == 1, 'case (%d,%d,%d) of order %d is not in the case list exactly once' % (a, b, r, n))
    return names[0]


def lemma7_violation(good_c, full):
    """a set X that is c-good while V - X is good, or None; good_c[c][S] says whether S is c-good"""
    return next((X for X in range(full + 1) if (good_c[0][X] or good_c[1][X])
                 and good_c[0][full & ~X] and good_c[1][full & ~X]), None)


def place_low(g):
    n = len(g)
    E = [[r.count(c) % 2 == 0 for r in g] for c in (1, 2)]
    if sum(E[0]) < sum(E[1]):
        g, E = swap_colours(g), E[::-1]
    groups = [[v for v in range(n) if (E[0][v], E[1][v]) == t] for t in ((True, True), (True, False), (False, True), (False, False))]
    return 'low:10:%d,%d,%d' % tuple(map(len, groups[:3])), groups, g


def solver_accepts(F, h, scratch):
    units = [[(1 if h[u][v] == c + 1 else -1) * F.x(u, v, c)] for u, v in F.pairs for c in (0, 1)]
    F.cl += units
    return verify.has_model(CADICAL, F, os.path.join(scratch, 't.cnf'))


def random_graph(rng, n, low):
    if low:                                           # all colour degrees at most 3
        g = [[0] * n for _ in range(n)]
        for c in (1, 2):
            pairs = list(combinations(range(n), 2))
            rng.shuffle(pairs)
            for u, v in pairs:
                if not g[u][v] and g[u].count(c) < 3 and g[v].count(c) < 3 and rng.random() < .9:
                    g[u][v] = g[v][u] = c
    else:
        p, q = rng.choice((.4, .5, .7, .9, 1)), rng.choice((.1, .2, .3, .5))
        g = [[0] * n for _ in range(n)]
        for u, v in combinations(range(n), 2):
            g[u][v] = g[v][u] = rng.choices((0, 1, 2), (1 - p, p * (1 - q), p * q))[0]
    return normal_form(g)


def without_clauses_of(case, partitions):
    """the formula of the case, minus the clauses 'this 3-partition is not a majority partition' of the
    given partitions.  Nothing else is changed: the variables and all other clauses are the same."""
    made, drop = [], []

    class Recorder(encode.Formula):
        def __init__(self, n):
            super().__init__(n)
            made.append(self)

    def watched(n):
        for P in ALL_PARTITIONS(n):
            yield P                                   # here the program adds the clause of P, as the last one
            if P in partitions:
                drop.append(len(made[0].cl) - 1)
    original = encode.Formula
    try:
        encode.Formula, encode.three_partitions = Recorder, watched
        F = encode.build(case)
    finally:
        encode.Formula, encode.three_partitions = original, ALL_PARTITIONS
    need(F.text() == encode.build(case).text(), 'the recorded formula is not the formula of case ' + case)
    need(len(made) == 1 and len(set(drop)) == len(partitions), 'the clauses of the partitions were not found in case ' + case)
    for i, P in zip(drop, (P for P in ALL_PARTITIONS(F.n) if P in partitions)):
        if case.startswith('low'):                    # its clause names, for each class, the variables 'too many neighbours'
            want = [F.over_memo[v, c, tuple(u for u in S if u != v)] for S in P if len(S) > 1 for v in S for c in (0, 1)]
        else:
            want = [F.B[S] for S in P if len(S) > 1]
        need(F.cl[i] == want, 'not the clause of the partition %s in case %s' % (P, case))
    gone = set(drop)
    F.cl = [c for i, c in enumerate(F.cl) if i not in gone]
    return F


class FirstProgram:
    """collects the results of the test for the first program"""
    def __init__(self):
        self.scratch = tempfile.mkdtemp()
        self.accepted, self.negative = {}, {}

    def place(self, g):
        """(name of the case in the proof, graph with the names of the case, all names of vertices sorted), or None"""
        if max(max(r.count(1), r.count(2)) for r in g) <= 3 and len(g) == 10:
            case, groups, h = place_low(g)
            need(case in verify.first_roots(), 'case %s is not in the list' % case)
        else:
            placed = place_abr(g)
            if placed is None:
                return None
            case, groups, h = real_case(*placed[0]), placed[1], placed[2]
        return case, order_groups(h, groups, key1, True)

    def check(self, case, h):
        n, tables = len(h), good_tables(h)
        good = [x and y for x, y in zip(*tables)]
        majority = [P for P in ALL_PARTITIONS(n) if all(good[sum(1 << v for v in S)] for S in P)]
        need(majority, 'a bad graph on %d vertices' % n)
        need(not solver_accepts(encode.build(case), h, self.scratch), 'a graph with a majority partition is accepted in case ' + case)
        F = without_clauses_of(case, majority)
        if case.startswith('abrD') and lemma7_violation(tables, (1 << n) - 1) is not None:
            need(not solver_accepts(F, h, self.scratch), 'a graph that violates Lemma 7 is accepted in case ' + case)
            need(solver_accepts(without_clauses_of(case.replace('abrD', 'abr'), majority), h, self.scratch), 'rejected, but not because of Lemma 7: case ' + case)
            self.negative[case] = self.negative.get(case, 0) + 1
        else:
            need(solver_accepts(F, h, self.scratch), 'a real graph is rejected in case ' + case)
            self.accepted[case] = self.accepted.get(case, 0) + 1

    def report(self, title):
        shutil.rmtree(self.scratch)
        a, b = self.accepted, self.negative
        print('first program, %s: %d graphs in %d cases accepted without the clauses of their majority partitions, and rejected with them: %s'
              % (title, sum(a.values()), len(a), ' '.join('%s(%d)' % t for t in sorted(a.items()))), flush=True)
        if b:
            print('  negative control for Lemma 7: %d graphs that violate it are rejected because of its clauses: %s'
                  % (sum(b.values()), ' '.join('%s(%d)' % t for t in sorted(b.items()))), flush=True)


def test_random(low, attempts, per_case, seed):
    rng, seen, T = random.Random(seed), {}, FirstProgram()
    for _ in range(attempts):
        n = 10 if low else rng.choice((7, 8, 9, 9, 10, 10))
        g = random_graph(rng, n, low)
        if min(r.count(1) + r.count(2) for r in g) < 3 or (n == 10 and low != (max(max(r.count(1), r.count(2)) for r in g) <= 3)):
            continue
        placed = T.place(g)
        if placed is None or seen.get(placed[0], 0) >= per_case:
            continue
        T.check(*placed)
        seen[placed[0]] = seen.get(placed[0], 0) + 1
    T.report('random graphs, colour degrees at most 3' if low else 'random graphs')


def test_fixed():
    """tests/graphs_first.txt: lines 'CASE ROWS' and 'CASE ROWS violates-lemma-7'"""
    T, extra = FirstProgram(), []
    lines = [l.split() for l in open(os.path.join(ROOT, 'tests', 'graphs_first.txt')) if l.strip() and not l.startswith('#')]
    need(len({t[1] for t in lines}) == len(lines), 'graphs_first.txt: a graph is listed twice')
    for t in lines:
        g = [[int(x) for x in r] for r in t[1].split('/')]
        n = len(g)
        need(all(len(r) == n and set(r) <= {0, 1, 2} for r in g) and all(g[u][u] == 0 and g[u][v] == g[v][u] for u in range(n) for v in range(n)), 'graphs_first.txt: not a graph')
        need(g == normal_form([r[:] for r in g]) and min(r.count(1) + r.count(2) for r in g) >= 3, 'graphs_first.txt: not in normal form, or a small total degree')
        case, h = T.place(g)
        need(case == t[0], 'graphs_first.txt: a graph of case %s is listed under %s' % (case, t[0]))
        before = sum(T.negative.values())
        T.check(case, h)
        need((sum(T.negative.values()) > before) == (t[2:] == ['violates-lemma-7']), 'graphs_first.txt: wrong remark about Lemma 7')
        extra.append(h)
    r2 = {c: k for c, k in T.accepted.items() if c.startswith('abr') and not c.endswith(',1')}
    T.report('graphs of graphs_first.txt')
    print('  among them with r >= 2: %d graphs, %s' % (sum(r2.values()), ' '.join('%s(%d)' % t for t in sorted(r2.items()))), flush=True)


class Clauses:
    """a formula read from its text"""
    def __init__(self, text, drop=(), extra=()):
        head, *rows = text.decode().split('\n')[:-1]
        cl = [[int(x) for x in l.split()[:-1]] for l in rows]
        need(head == 'p cnf %s %d' % (head.split()[2], len(cl)), 'wrong head of a formula')
        self.nv, self.cl = int(head.split()[2]), [c for i, c in enumerate(cl) if i not in drop] + [list(c) for c in extra]
        self.size = len(cl)

    def text(self):
        return ('p cnf %d %d\n' % (self.nv, len(self.cl)) + ''.join(' '.join(map(str, c)) + ' 0\n' for c in self.cl)).encode()


def test_triple(count, seed):
    rng, scratch, text = random.Random(seed), tempfile.mkdtemp(), verify.build1('triple:7')
    triples, pairs, tested = list(combinations(range(7), 3)), list(combinations(range(7), 2)), 0
    first = Clauses(text).size - len(triples)         # the last 35 clauses belong to the triples, in this order
    try:
        for _ in range(count):
            p, q = rng.choice((.4, .6, .8, 1)), rng.choice((.1, .3, .5))
            g = [[0] * 7 for _ in range(7)]
            for u, v in pairs:
                g[u][v] = g[v][u] = rng.choices((0, 1, 2), (1 - p, p * (1 - q), p * q))[0]
            good = good_table(g)
            fine = [i for i, S in enumerate(triples) if good[sum(1 << v for v in S)]]
            need(fine, 'a graph on 7 vertices without a good triple')
            units = [[(1 if g[u][v] == c + 1 else -1) * (2 * i + 1 + c)] for i, (u, v) in enumerate(pairs) for c in (0, 1)]
            path = os.path.join(scratch, 't.cnf')
            need(verify.has_model(CADICAL, Clauses(text, {first + i for i in fine}, units), path), 'Lemma 4: a real graph is rejected')
            one = rng.choice(fine)
            need(not verify.has_model(CADICAL, Clauses(text, {first + i for i in fine if i != one}, units), path), 'Lemma 4: a good triple passes as bad')
            tested += 1
    finally:
        shutil.rmtree(scratch)
    print('formula of Lemma 4: %d graphs on 7 vertices accepted without the clauses of their good triples, rejected with one of them' % tested, flush=True)


def test_order11():
    scratch, cases = tempfile.mkdtemp(), []
    files = [os.path.join(ROOT, 'graph', 'graph11.txt')] + verify.other_bad_graphs(ROOT)
    try:
        for f in files:
            n, edges = verify.read_graph(f)
            need(n == 11 and verify.count_majority_maps(n, edges) == 0, os.path.basename(f) + ' is not a bad graph on 11 vertices')
            g = normal_form([[edges.get((min(u, v), max(u, v)), 0) for v in range(n)] for u in range(n)])
            need(min(r.count(1) + r.count(2) for r in g) >= 3, 'small total degree')
            par, groups, h = place_abr(g)
            case = 'abr:%d:%d,%d,%d' % par
            h = order_groups(h, groups, key1, True)
            need(solver_accepts(encode.build(case), h, scratch), 'the bad graph %s is rejected in case %s' % (os.path.basename(f), case))
            cases.append(case)
    finally:
        shutil.rmtree(scratch)
    print('first program, order 11: %d bad graphs, each accepted by the unchanged formula of its case: %s'
          % (len(cases), ' '.join('%s(%d)' % (c, cases.count(c)) for c in sorted(set(cases)))), flush=True)


def place_second(g, O):
    """(matrix, graph with the names of the case): the choices of Section 8, for the order O of the matrices"""
    n = len(g)
    N, full = neighbours(g), (1 << n) - 1

    def cuts(c):
        def ok(S):
            return all(2 * pc(N[c][v] & S) <= pc(N[c][v]) for v in vertices(S))
        return [X for X in range(1, full, 2) if ok(X) and ok(full & ~X)]
    best = None
    for V, W in product(cuts(0), cuts(1)):
        m = [[V & W, V & ~W], [full & ~V & W, full & ~V & ~W]]
        need(all(x for r in m for x in r), 'empty cell')
        k = O.index(encode2.canon(tuple(tuple(map(pc, r)) for r in m)))
        if best is None or k < best[0]:
            best = (k, m)
    k, m = best
    found = []
    for tr, a, b in product((0, 1), repeat=3):        # exchanges that give the listed matrix
        t = [[m[j][i] if tr else m[i][j] for j in (0, 1)] for i in (0, 1)]
        cells = [t[i ^ a][j ^ b] for i in (0, 1) for j in (0, 1)]
        if tuple(map(pc, cells)) == O[k]:
            h = order_groups(swap_colours(g) if tr else g, [vertices(S) for S in cells], key2, False)
            found.append(([(r.count(c) % 2 == 0) for r in h for c in (1, 2)], h))
    return O[k], min(found)[1]


def false_clauses(e, h):
    val, wrong = e.evaluate(h)
    out = [c for c in e.cl if not any(val[abs(l)] == (l > 0) for l in c)]
    need(len(out) == sum(wrong.values()), 'evaluate() counts wrongly')
    return out


def test_second():
    """tests/graphs_second.txt: lines 'CASE ROWS'"""
    seen, number = {}, 0
    roots = ['all:7', 'all:8'] + verify.second_roots(9) + verify.second_roots(10)
    lines = [l.split() for l in open(os.path.join(ROOT, 'tests', 'graphs_second.txt')) if l.strip() and not l.startswith('#')]
    need(len({t[1] for t in lines}) == len(lines), 'graphs_second.txt: a graph is listed twice')
    built = (None, None)
    for case, rows in lines:
        g = [[int(x) for x in r] for r in rows.split('/')]
        n = len(g)
        need(g == normal_form([r[:] for r in g]) and min(r.count(1) + r.count(2) for r in g) >= 3, 'graphs_second.txt: not in normal form, or a small total degree')
        tables = good_tables(g)
        need(lemma7_violation(tables, (1 << n) - 1) is None, 'graphs_second.txt: a graph violates Lemma 7')
        if n <= 8:
            name, h = 'all:%d' % n, order_groups(g, [list(range(n))], lambda h, i, j: key2(h, i, j)[::2], False)
        else:
            m, h = place_second(g, encode2.ORDER[n])
            name = 'mat:%d:%d,%d,%d,%d' % ((n,) + m)
        need(name == case and name in roots, 'graphs_second.txt: a graph of case %s is listed under %s' % (name, case))
        if built[0] != name:
            built = (name, encode2.build(name))
        e = built[1]
        good = [x and y for x, y in zip(*good_tables(h))]
        majority = [[sum(1 << v for v in S) for S in P] for P in ALL_PARTITIONS(n) if all(good[sum(1 << v for v in S)] for S in P)]
        need(majority, 'a bad graph on %d vertices' % n)
        want = sorted(sorted(e.Bv[c, S] for S in P if pc(S) > 1 for c in (0, 1)) for P in majority)
        need(sorted(map(sorted, false_clauses(e, h))) == want, 'case %s: other clauses are false than those of the majority partitions' % case)
        seen[case] = seen.get(case, 0) + 1
        number += len(majority)
    print('second program, orders 7 to 10: %d graphs in %d of %d cases; exactly the %d clauses of their majority partitions are false: %s'
          % (sum(seen.values()), len(seen), len(roots), number, ' '.join('%s(%d)' % (r, seen[r]) for r in roots if r in seen)), flush=True)
    print('  cases without a test graph: %s' % (' '.join(r for r in roots if r not in seen) or 'none'), flush=True)


def test_second11(seed):
    rng = random.Random(seed)
    n, edges = verify.read_graph(os.path.join(ROOT, 'graph', 'graph11.txt'))
    g = [[edges.get((min(u, v), max(u, v)), 0) for v in range(n)] for u in range(n)]
    order = list(range(n))
    rng.shuffle(order)
    g = normal_form(relabel(g, order))
    O = sorted(encode2.all_matrices(n))
    rng.shuffle(O)
    m, h = place_second(g, O)
    e = encode2.build_matrix(n, m, O)
    need(not false_clauses(e, h), 'clauses violated by a real bad graph: %s' % e.evaluate(h)[1])
    print('second program: the bad graph on 11 vertices satisfies all %d clauses, matrix %s' % (len(e.cl), m), flush=True)


if __name__ == '__main__':
    parts = {'random': lambda: test_random(False, 12000, 3, 1), 'low': lambda: test_random(True, 6000, 3, 2), 'fixed': test_fixed,
             'triple': lambda: test_triple(60, 5),
             'order11': test_order11, 'second': test_second, 'second11': lambda: test_second11(3)}
    try:
        need(CADICAL, 'cadical was not found')
        need(set(sys.argv[1:]) <= set(parts), 'unknown part')
        for p in sys.argv[1:] or parts:
            parts[p]()
    except verify.Failure as x:
        print('FAILED:', x)
        sys.exit(1)
    print('ENCODER TESTS PASSED')
