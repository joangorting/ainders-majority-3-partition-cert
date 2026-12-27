#!/usr/bin/env python3
"""First proof: from a case name to a propositional formula (DIMACS CNF).

Every formula has this meaning: if a bad graph (a 2-edge-coloured graph without
a majority 3-partition) belongs to the case, then the formula is satisfiable.
So an unsatisfiable formula shows that no bad graph belongs to the case.

Case names (section and lemma numbers refer to the paper):
  abr:n:a,b,r   Section 5. a = size of a largest good set A, b = largest size of a
                good set B disjoint from such an A, r + 1 = size of a smallest bad
                set in the rest C.  Vertex order: A, B, v, U, other vertices of C.
  abrD:n:a,b,r  the same case with the extra clauses of Lemma 7.
  cell:10:m     Section 6. No good 4-set; 2x2 matrix of good cells, type m = 1, 2, 3.
  low:10:b,p,q  Section 7. All colour degrees <= 3; b vertices even in both colours,
                p even in colour 1 only, q even in colour 2 only.
Order-10 cases of the types abr, abrD and cell also contain the clause "some
colour degree is at least 4"; Section 7 covers the opposite situation.

Vertices are 0..n-1.  The colours 1, 2 of the paper are 0, 1 in this file.
Variable x(u,v,c), numbered 1..n(n-1): the edge uv is present and has colour c.
Usage: encode.py CASE OUT.cnf        (standard library only)
"""
import sys
from itertools import combinations


class CaseError(Exception):
    pass


class Formula:
    def __init__(self, n):
        self.n = n
        self.cl = []
        self.pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        self.pid = {e: i for i, e in enumerate(self.pairs)}
        self.nv = 2 * len(self.pairs)
        self.ge_tab = {}
        self.odd = {}
        self.count_memo = {}
        self.over_memo = {}
        for u, v in self.pairs:                       # at most one colour per edge
            self.add(-self.x(u, v, 0), -self.x(u, v, 1))

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, *lits):
        self.cl.append(list(lits))

    def x(self, u, v, c):
        if u > v:
            u, v = v, u
        return 2 * self.pid[u, v] + 1 + c

    # ---------------------------------------------------------------- degrees
    def ge(self, v, c, j):
        """literal for d_c(v) >= j, or True / False when that is known"""
        if j <= 0:
            return True
        return self.ge_tab[v, c][j] if j <= self.n - 1 else False

    def degree_counter(self, v, c):
        """unary counter: after the last step cur[j] <=> d_c(v) >= j"""
        prev = {}
        for k, l in enumerate([self.x(v, u, c) for u in range(self.n) if u != v]):
            cur = {}
            for j in range(1, k + 2):
                p = prev.get(j)
                z = True if j == 1 else prev.get(j - 1)
                if p is None and z is True:
                    cur[j] = l
                    continue
                t = self.new()
                cur[j] = t
                if p:
                    self.add(-p, t)
                self.add(*([-l, t] + ([] if z is True else [-z])))
                self.add(*([-t, l] + ([p] if p else [])))
                if z is not True:
                    self.add(*([-t, z] + ([p] if p else [])))
            prev = cur
        self.ge_tab[v, c] = prev
        return prev

    def exact_degree(self, v, c, d):
        """clause prefix saying: d_c(v) is not exactly d"""
        t = self.ge_tab[v, c]
        return ([-t[d]] if d >= 1 else []) + ([t[d + 1]] if d + 1 <= self.n - 1 else [])

    def degrees(self, even=None):
        """Degree counters and parities.  even=None: parity is a variable odd[v,c].
        Otherwise even(v,c) fixes the parity of every colour degree."""
        n = self.n
        for v in range(n):
            for c in range(2):
                t = self.degree_counter(v, c)
                if even is None:
                    self.odd[v, c] = self.new()
                for j in range(1, n - 1):
                    self.add(-t[j + 1], t[j])
                for d in range(n):
                    if even is None:
                        o = self.odd[v, c]
                        self.add(*(self.exact_degree(v, c, d) + [o if d % 2 else -o]))
                    elif (d % 2 == 0) != even(v, c):
                        self.add(*self.exact_degree(v, c, d))

    def parity_normal_form(self):
        """Lemma 1: two vertices of even colour-c degree are joined in the other colour"""
        for u, v in self.pairs:
            for c in range(2):
                self.add(self.odd[u, c], self.odd[v, c], self.x(u, v, 1 - c))
        for u, v in self.pairs:                       # implied, helps the solver
            self.add(self.odd[u, 0], self.odd[u, 1], self.odd[v, 0], self.odd[v, 1])

    def total_degree_3(self):
        """Lemma 2: d_1(v) + d_2(v) >= 3"""
        for v in range(self.n):
            for i in range(3):
                self.add(self.ge(v, 0, i + 1), self.ge(v, 1, 3 - i))

    # ------------------------------------------------------- good and bad sets
    def c_good(self, S, c, v=None):
        """the set S is c-good (only the condition at v, if v is given)"""
        for w in (S if v is None else [v]):
            rest = [u for u in S if u != w]
            for r in range(1, len(S)):
                for U in combinations(rest, r):
                    g = self.ge(w, c, 2 * r)
                    self.add(*([-self.x(w, u, c) for u in U] + ([] if g is False else [g])))

    def good(self, S):
        for v in S:
            for c in range(2):
                self.c_good(S, c, v)

    def at_least(self, v, c, S, j):
        """t => v has at least j colour-c neighbours in S"""
        if j == 0:
            return True
        if len(S) < j:
            return False
        key = (v, c, S, j)
        if key in self.count_memo:
            return self.count_memo[key]
        l = self.x(v, S[-1], c)
        p = self.at_least(v, c, S[:-1], j)
        z = self.at_least(v, c, S[:-1], j - 1)
        if p is False and z is True:
            self.count_memo[key] = l
            return l
        t = self.new()
        self.count_memo[key] = t
        c1, c2 = [-t, l], [-t]
        if p is not False:
            c1.append(p)
            c2.append(p)
        self.add(*c1)
        if z is not True:
            if z is not False:
                c2.append(z)
            self.add(*c2)
        return t

    def over(self, v, c, S):
        """t => v has more than d_c(v)/2 colour-c neighbours in S"""
        key = (v, c, S)
        if key in self.over_memo:
            return self.over_memo[key]
        t = self.new()
        self.over_memo[key] = t
        j = 0
        while 2 * j <= self.n - 1:                    # d_c(v) >= 2j forces >= j+1 in S
            w = self.at_least(v, c, S, j + 1)
            cond = [-t] + ([-self.ge(v, c, 2 * j)] if j else [])
            if w is False:
                self.add(*cond)
                break
            self.add(*(cond + [w]))
            j += 1
        return t

    def over_list(self, S, colours):
        return [self.over(v, c, tuple(u for u in S if u != v)) for v in S for c in colours]

    def c_bad(self, S, c):
        self.add(*self.over_list(S, (c,)))

    def bad_variables(self, mx, good_sets, small=0, first_small=0, Z=None):
        """B[S] => S is bad, for 2 <= |S| <= mx; all sets of size mx are bad; subsets of
        the given good sets, and sets of at most `small` vertices >= first_small, are good"""
        n = self.n
        self.B = {}
        for k in range(2, mx + 1):
            for S in combinations(range(n), k):
                self.B[S] = self.new()
        known = {}
        for S in self.B:
            if len(S) == mx:
                known[S] = True
            if any(set(S) <= set(Q) for Q in good_sets) or (len(S) <= small and min(S) >= first_small):
                known[S] = False
            if S == Z:
                known[S] = True
        for S, t in self.B.items():
            if known.get(S) is False:
                self.add(-t)
                continue
            self.add(*([-t] + self.over_list(S, (0, 1))))
            if known.get(S):
                self.add(t)
            if len(S) < mx:
                for u in range(n):
                    if u not in S:
                        self.add(-t, self.B[tuple(sorted(S + (u,)))])

    def one_is_bad(self, *sets):
        self.add(*[self.B[S] for S in sets if len(S) > 1])

    # --------------------------------------------------------- order the labels
    def lex(self, p, q):
        """the bit vector p is lexicographically >= q"""
        eq = None
        for k, (r, t) in enumerate(zip(p, q)):
            pre = [] if eq is None else [-eq]
            self.add(*(pre + [r, -t]))
            if k == len(p) - 1:
                break
            e = self.new()
            self.add(*(pre + [r, t, e]))
            self.add(*(pre + [-r, -t, e]))
            eq = e

    def degree_vector(self, v):
        return [self.ge(v, c, d) for c in range(2) for d in range(1, self.n)]

    def order_groups(self, grp):
        """inside each group the pair (degree vector, adjacency row) does not increase"""
        for i, j in self.pairs:
            if grp[i] != grp[j]:
                continue
            p, q = self.degree_vector(i), self.degree_vector(j)
            for u in range(self.n):
                if u in (i, j):
                    continue
                p += [self.x(i, u, 0), self.x(i, u, 1)]
                q += [self.x(j, u, 0), self.x(j, u, 1)]
            self.lex(p, q)

    def some_degree_4(self):
        self.add(*[self.ge(v, c, 4) for v in range(self.n) for c in range(2)])

    def text(self):
        return ('p cnf %d %d\n' % (self.nv, len(self.cl))
                + ''.join(' '.join(map(str, c)) + ' 0\n' for c in self.cl)).encode()


def three_partitions(n):
    """all partitions of 0..n-1 into exactly three nonempty classes"""
    def rec(k, cls):
        if n - k < 3 - len(cls):
            return
        if k == n:
            yield [tuple(c) for c in cls]
            return
        for i in range(len(cls)):
            cls[i].append(k)
            yield from rec(k + 1, cls)
            cls[i].pop()
        if len(cls) < 3:
            cls.append([k])
            yield from rec(k + 1, cls)
            cls.pop()
    yield from rec(0, [])


def case_abr(n, a, b, r, lemma7, high):
    c_size = n - a - b
    if not (a >= b >= 1 and r >= 1 and c_size >= r + 1):
        raise CaseError('impossible parameters')
    F = Formula(n)
    A, B = tuple(range(a)), tuple(range(a, a + b))
    v0 = a + b
    U = tuple(range(v0 + 1, v0 + 1 + r))
    grp = [0] * a + [1] * b + [2] + [3] * r + [4] * (c_size - 1 - r)
    F.degrees()
    F.parity_normal_form()
    F.total_degree_3()
    F.bad_variables(a + 1, (A, B), small=r, first_small=v0, Z=(v0,) + U)
    F.good(A)
    F.good(B)
    # b is maximal: no good a-set has a disjoint good (b+1)-set
    for X in combinations(range(n), a):
        for Y in combinations([u for u in range(n) if u not in X], b + 1):
            if b + 1 == a and X > Y:
                continue
            if b + 1 <= a:
                F.one_is_bad(X, Y)
    if r >= 2:
        # here B[S] must also be true for every bad set S with at most r vertices ...
        for v in range(n):
            for c in range(2):
                for k in range(1, r):
                    for W in combinations([u for u in range(n) if u != v], k):
                        g = F.ge(v, c, 2 * k)
                        F.add(*([-F.x(v, u, c) for u in W] + ([] if g is False else [g])
                                + [F.B[tuple(sorted(W + (v,)))]]))
        # ... and r is minimal over all pairs: the rest of any other pair has no bad r-set
        for X in combinations(range(n), a):
            for Y in combinations([u for u in range(n) if u not in X], b):
                if a == b and X > Y:
                    continue
                for S in combinations([u for u in range(n) if u not in X and u not in Y], r):
                    F.add(*([F.B[Z] for Z in (X, Y) if len(Z) > 1] + [-F.B[S]]))
    if lemma7:                                        # X is c-bad or V - X is bad
        for k in range(max(2, n - a), n + 1):
            for X in combinations(range(n), k):
                Y = tuple(u for u in range(n) if u not in X)
                for c in range(2):
                    F.add(*(F.over_list(X, (c,)) + ([F.B[Y]] if len(Y) > 1 else [])))
    for P in three_partitions(n):                     # no majority 3-partition
        if max(map(len, P)) <= a:
            F.one_is_bad(*P)
    for u in U:                                       # Lemma 6: the star at v0 in colour 1
        F.add(F.x(v0, u, 0))
    F.add(-F.ge(v0, 0, 2 * r))
    F.order_groups(grp)
    if a == b:
        F.lex(F.degree_vector(0), F.degree_vector(a))
    if high:
        F.some_degree_4()
    return F


def case_cell(m):
    n = 10
    if m not in (1, 2, 3):
        raise CaseError('unknown cell type')
    sizes = (3, 3, 3, 1) if m == 1 else (3, 3, 2, 2)
    # place[k] = (row, column) of the k-th cell; types: [[3,3],[3,1]], [[3,3],[2,2]], [[3,2],[2,3]]
    place = [(0, 0), (0, 1), (1, 0), (1, 1)] if m < 3 else [(0, 0), (1, 1), (0, 1), (1, 0)]
    cells, o = [], 0
    for k in sizes:
        cells.append(tuple(range(o, o + k)))
        o += k
    grp = [i for i, k in enumerate(sizes) for _ in range(k)]
    F = Formula(n)
    F.degrees()
    F.parity_normal_form()
    F.total_degree_3()
    F.bad_variables(4, cells)
    for Q in cells:
        F.good(Q)
    rows = [tuple(v for k in range(4) if place[k][0] == i for v in cells[k]) for i in range(2)]
    cols = [tuple(v for k in range(4) if place[k][1] == i for v in cells[k]) for i in range(2)]
    for c, sides in ((0, rows), (1, cols)):           # rows are 1-good, columns 2-good
        for S in sides:
            F.c_good(S, c)
            for Q in combinations(S, 4):
                F.c_bad(Q, 1 - c)
    for S in combinations(range(n), 7):
        for c in range(2):
            F.c_bad(S, c)
    F.order_groups(grp)
    if m >= 2:                                        # exchange of two cells of size 3
        F.lex(F.degree_vector(0), F.degree_vector(3))

    # colour exchange: #{v : d_2(v) >= 4} <= #{v : d_1(v) >= 4}
    def counter(L, up):
        prev = {}
        for i, l in enumerate(L):
            cur = {}
            for j in range(1, i + 2):
                t = F.new()
                cur[j] = t
                p = prev.get(j)
                q = True if j == 1 else prev.get(j - 1)
                if up:
                    if p:
                        F.add(-p, t)
                    F.add(*([-l, t] + ([] if q is True else [-q])))
                else:
                    F.add(*([-t, l] + ([p] if p else [])))
                    if q is not True:
                        F.add(*([-t, q] + ([p] if p else [])))
            prev = cur
        return prev
    k2 = counter([F.ge(v, 1, 4) for v in range(n)], True)
    k1 = counter([F.ge(v, 0, 4) for v in range(n)], False)
    if m != 2:                                        # type 2 already uses the exchange
        for j in k2:
            F.add(-k2[j], k1[j])
    F.some_degree_4()
    return F


def case_low(n, b, p, q):
    if b not in (0, 1) or min(p, q) < 0 or b + p + q > n:
        raise CaseError('impossible parity class')
    grp = [0] * b + [1] * p + [2] * q + [3] * (n - b - p - q)
    F = Formula(n)

    def even(v, c):
        return grp[v] == 0 or grp[v] == 1 + c
    for u, v in F.pairs:
        for c in range(2):
            if even(u, c) and even(v, c):
                F.add(F.x(u, v, 1 - c))
    F.degrees(even)
    F.total_degree_3()
    for v in range(n):
        for c in range(2):
            F.add(-F.ge(v, c, 4))
    for P in three_partitions(n):
        lits = []
        for S in P:
            if len(S) > 1:
                lits += F.over_list(S, (0, 1))
        F.add(*lits)
    F.order_groups(grp)
    return F


def build(case):
    try:
        kind, n, par = case.split(':')
        n, par = int(n), [int(t) for t in par.split(',')]
    except ValueError:
        raise CaseError('cannot read case name %r' % case)
    if kind in ('abr', 'abrD') and len(par) == 3:
        return case_abr(n, *par, lemma7=(kind == 'abrD'), high=(n == 10))
    if kind == 'cell' and n == 10 and len(par) == 1:
        return case_cell(par[0])
    if kind == 'low' and n == 10 and len(par) == 3:
        return case_low(n, *par)
    raise CaseError('unknown case %r' % case)


if __name__ == '__main__':
    with open(sys.argv[2], 'wb') as f:
        f.write(build(sys.argv[1]).text())
