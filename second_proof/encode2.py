#!/usr/bin/env python3
"""Second proof: from a root name to a propositional formula (DIMACS CNF).

This program was written separately from first_proof/encode.py and uses another
case split (Section 8 of the paper): a bad graph is cut by a max cut of each
colour into a 2x2 matrix of good cells, for EVERY bad graph and not only when
there is no good 4-set.  The split by (a, b, r), Lemma 5 and the case of small
colour degrees are not used.

Root names:
  all:7            every bad graph on 7 vertices (no degree assumption)
  all:8            every bad graph on 8 vertices
  mat:n:p,q,r,s    n = 9 or 10, cell sizes [[p,q],[r,s]]

Variables carry a meaning ('sem'), so a real graph can be substituted into a
formula with evaluate(); the tests use this.
  x[c][u,v] : the edge uv has colour c (c = 0, 1)      D[c][v][k] : d_c(v) >= k
  Ev[c][v]  : d_c(v) is even                           M(v,c,T)   : |N_c(v)&T| > |N_c(v)-T|
  B(c,S)    : S is c-bad.   Vertex sets are bit masks.
Usage: encode2.py ROOT OUT.cnf        (standard library only)
"""
import sys
from itertools import combinations, product
from math import comb


class RootError(Exception):
    pass


def pc(z):
    return bin(z).count('1')


# ORDER fixes which matrix is "earliest" in the extremal choice.
ORDER = {
    9: [(6, 1, 1, 1), (5, 1, 1, 2), (5, 2, 1, 1), (4, 1, 1, 3), (4, 3, 1, 1), (4, 2, 1, 2),
        (4, 2, 2, 1), (3, 2, 1, 3), (3, 3, 2, 1), (3, 2, 2, 2)],
    10: [(7, 1, 1, 1), (5, 1, 1, 3), (6, 2, 1, 1), (6, 1, 1, 2), (4, 1, 1, 4), (5, 3, 1, 1),
         (4, 4, 1, 1), (5, 2, 1, 2), (5, 2, 2, 1), (4, 2, 1, 3), (4, 3, 1, 2), (4, 3, 2, 1),
         (4, 2, 2, 2), (3, 3, 3, 1), (3, 3, 2, 2), (3, 2, 2, 3)]}
# matrices for which the exchanges that fix the matrix are also used
SYMMETRIC = {(4, 2, 2, 2), (3, 3, 3, 1), (3, 3, 2, 2), (3, 2, 2, 3)}


def canon(m):
    """representative of a 2x2 size matrix under row, column and transpose exchange"""
    (a, b), (c, d) = m
    al = [(a, b, c, d), (b, a, d, c), (c, d, a, b), (d, c, b, a)]
    al += [(x[0], x[2], x[1], x[3]) for x in al]
    return max(al)


def all_matrices(n):
    return {canon(((a, b), (c, n - a - b - c)))
            for a in range(1, n) for b in range(1, n - a) for c in range(1, n - a - b)}


class Enc:
    def __init__(s, n, compact):
        s.n, s.compact, s.nv, s.cl, s.tag, s.cur = n, compact, 0, [], [], 'base'
        s.sem, s.x, s.Mv, s.Bv, s.full = [None], ({}, {}), {}, {}, (1 << n) - 1
        s.D = None
        for u, v in combinations(range(n), 2):
            for c in (0, 1):
                s.x[c][u, v] = s.x[c][v, u] = s.new(('x', c, u, v))
            s.add(-s.x[0][u, v], -s.x[1][u, v])

    def new(s, sem):
        s.nv += 1
        s.sem.append(sem)
        return s.nv

    def add(s, *l):
        s.cl.append(l)
        s.tag.append(s.cur)

    def degrees(s):
        n = s.n
        s.cur = 'deg'
        s.D = [[None] * n, [None] * n]
        s.Ev = [[None] * n, [None] * n]
        for c in (0, 1):
            for v in range(n):
                prev, pre = {}, 0
                for i, u in enumerate([u for u in range(n) if u != v]):
                    l = s.x[c][v, u]
                    pre |= 1 << u
                    cur = {}
                    for k in range(1, i + 2):         # y <=> a or (b and l)
                        y = cur[k] = s.new(('cnt', v, c, pre, k))
                        a = prev.get(k)
                        if a:
                            s.add(-a, y)
                        if k == 1:
                            s.add(-l, y)
                            s.add(*([-y, l] + ([a] if a else [])))
                        else:
                            b = prev[k - 1]
                            s.add(-b, -l, y)
                            s.add(*([-y, l] + ([a] if a else [])))
                            s.add(-y, b)
                    for k in range(2, i + 2):
                        s.add(-cur[k], cur[k - 1])
                    prev = cur
                D = s.D[c][v] = prev
                e = s.Ev[c][v] = s.new(('even', v, c))
                for k in range(n):
                    cl = [-D[k]] if k >= 1 else []
                    if k + 1 <= n - 1:
                        cl.append(D[k + 1])
                    s.add(*(cl + [e if k % 2 == 0 else -e]))

    def normal_form(s):
        s.cur = 'nf'
        for c in (0, 1):
            for u, w in combinations(range(s.n), 2):
                s.add(-s.Ev[c][u], -s.Ev[c][w], s.x[1 - c][u, w])
        for c in (0, 1):                              # the number of odd degrees is even
            p = -s.Ev[c][0]
            for v in range(1, s.n):
                o = -s.Ev[c][v]
                if v == s.n - 1:
                    s.add(p, -o)
                    s.add(-p, o)
                else:
                    q = s.new(('oddpar', c, v))
                    s.add(-q, p, o)
                    s.add(-q, -p, -o)
                    s.add(q, -p, o)
                    s.add(q, p, -o)
                    p = q

    def total_degree_3(s):
        s.cur = 'mindeg'
        for v in range(s.n):
            for k in range(3):
                s.add(s.D[0][v][k + 1], s.D[1][v][3 - k])

    def lits(s, v, c, T):
        return [s.x[c][v, u] if T >> u & 1 else -s.x[c][v, u] for u in range(s.n) if u != v]

    def M(s, v, c, T):
        """M => more than half of the colour-c edges at v go into T"""
        key = (v, c, T)
        if key in s.Mv:
            return s.Mv[key]
        save, s.cur = s.cur, 'M'
        y = s.Mv[key] = s.new(('M', v, c, T))
        t = pc(T)
        if t == 0:
            s.add(-y)
        else:
            if s.compact and s.D and 2 ** t < comb(s.n - 1, t):
                X = [s.x[c][v, u] for u in range(s.n) if T >> u & 1]
                for k in range(t + 1):                # d >= 2k forces |N & T| >= k+1
                    if 2 * k > s.n - 1:
                        break
                    pre = [-y] + ([-s.D[c][v][2 * k]] if k else [])
                    for C in combinations(X, t - k):
                        s.add(*(pre + list(C)))
            else:                                     # at least n-t of the n-1 literals hold
                for C in combinations(s.lits(v, c, T), t):
                    s.add(-y, *C)
            if s.D and 2 * t <= s.n - 1:
                s.add(-y, -s.D[c][v][2 * t])
            if s.D:
                s.add(-y, s.D[c][v][1])
        s.cur = save
        return y

    def not_M(s, v, c, T):
        """at most half of the colour-c edges at v go into T"""
        for C in combinations(s.lits(v, c, T), s.n - pc(T)):
            s.add(*[-l for l in C])

    def B(s, c, S):
        if (c, S) in s.Bv:
            return s.Bv[c, S]
        save, s.cur = s.cur, 'B'
        y = s.Bv[c, S] = s.new(('B', c, S))
        s.add(-y, *[s.M(v, c, S & ~(1 << v)) for v in range(s.n) if S >> v & 1])
        s.cur = save
        return y

    def bad(s, S):
        return [] if pc(S) <= 1 else [s.B(0, S), s.B(1, S)]

    def monotone(s):
        s.cur = 'mono'
        for (v, c, T), y in list(s.Mv.items()):
            for u in range(s.n):
                if u != v and not T >> u & 1:
                    z = s.Mv.get((v, c, T | 1 << u))
                    if z:
                        s.add(-y, z)
        for (c, S), y in list(s.Bv.items()):
            for u in range(s.n):
                if not S >> u & 1:
                    z = s.Bv.get((c, S | 1 << u))
                    if z:
                        s.add(-y, z)
            for v in range(s.n):
                if S >> v & 1 and (v, c, S & ~(1 << v)) in s.Mv:
                    s.add(-s.Mv[v, c, S & ~(1 << v)], y)

    def no_majority_partition(s):
        s.cur = 'part3'
        f = s.full
        for A in range(1, f + 1, 2):                  # the class of vertex 0
            rest = f & ~A
            if not rest:
                s.add(*s.bad(A))
                continue
            low = rest & -rest
            r2 = rest & ~low
            sub = r2
            while True:
                Bm = low | sub
                s.add(*(s.bad(A) + s.bad(Bm) + s.bad(rest & ~Bm)))
                if sub == 0:
                    break
                sub = (sub - 1) & r2

    def lemma7(s):
        """X good and V - X c-good is impossible"""
        s.cur = 'bip'
        for X in range(1, s.full):
            Y = s.full & ~X
            bx = s.bad(X)
            if pc(Y) <= 1:
                s.add(*bx)
            else:
                for c in (0, 1):
                    s.add(*(bx + [s.B(c, Y)]))

    def lex_chain(s, seq, name):
        """(first entries) <= (second entries) as bit vectors; an extra variable per step"""
        p = None
        for t, (l, r) in enumerate(seq):
            if l == r:
                continue
            g = [] if p is None else [-p]
            s.add(*(g + [-l, r]))
            if name[0] == 'pair' and t == len(seq) - 1:
                break
            q = s.new(('eqpre',) + name[1:] + (tuple(seq[:t + 1]),))
            s.add(*(g + [l, r, q]))
            s.add(*(g + [-l, -r, q]))
            p = q

    def order_cells(s, cells, degree_key):
        """inside each cell (parities, degree vector if degree_key, row) does not decrease"""
        s.cur = 'lex'
        for cl in cells:
            for i, j in combinations(cl, 2):
                seq = [(s.Ev[c][i], s.Ev[c][j]) for c in (0, 1)]
                if degree_key:
                    seq += [(s.D[c][i][k], s.D[c][j][k]) for c in (0, 1) for k in range(1, s.n)]
                for w in range(s.n):
                    if w not in (i, j):
                        seq += [(s.x[1][i, w], s.x[1][j, w]), (s.x[0][i, w], s.x[0][j, w])]
                s.lex_chain(seq, ('pair', i, j))

    def text(s):
        return ('p cnf %d %d\n' % (s.nv, len(s.cl))
                + ''.join(' '.join(map(str, c)) + ' 0\n' for c in s.cl)).encode()

    def evaluate(s, g):
        """substitute the graph g[u][v] in {0,1,2}: (values, number of false clauses per tag)"""
        n = s.n
        val = [None] * (s.nv + 1)
        N = [[sum(1 << u for u in range(n) if g[v][u] == c) for v in range(n)] for c in (1, 2)]

        def over(v, c, T):
            return pc(N[c][v] & T) > pc(N[c][v] & ~T)
        for i in range(1, s.nv + 1):
            q = s.sem[i]
            k = q[0]
            if k == 'x':
                r = g[q[2]][q[3]] == q[1] + 1
            elif k == 'cnt':
                r = pc(N[q[2]][q[1]] & q[3]) >= q[4]
            elif k == 'even':
                r = pc(N[q[2]][q[1]]) % 2 == 0
            elif k == 'oddpar':
                r = sum(pc(N[q[1]][v]) % 2 for v in range(q[2] + 1)) % 2 == 1
            elif k == 'M':
                r = over(q[1], q[2], q[3])
            elif k == 'B':
                r = any(over(v, q[1], q[2] & ~(1 << v)) for v in range(n) if q[2] >> v & 1)
            else:
                r = all(val[a] == val[b] for a, b in q[3])
            val[i] = r
        wrong = {}
        for c, t in zip(s.cl, s.tag):
            if not any(val[abs(l)] == (l > 0) for l in c):
                wrong[t] = wrong.get(t, 0) + 1
        return val, wrong


def stabiliser(shape):
    """exchanges (other than the identity) of rows, columns, transpose that fix the matrix"""
    out = []
    for tr, a, b in product((0, 1), repeat=3):
        src = []
        for i, j in product((0, 1), repeat=2):
            x, y = i ^ a, j ^ b
            if tr:
                x, y = y, x
            src.append(2 * x + y)
        if tuple(shape[k] for k in src) == tuple(shape) and (tr or a or b):
            out.append((src, tr))
    return out


def use_exchanges(e, cells, shape):
    """the parity keys are <= their image under every exchange (a transpose swaps the colours)"""
    e.cur = 'sym'
    for src, tr in stabiliser(shape):
        seq = []
        for k in range(4):
            for v, w in zip(cells[k], cells[src[k]]):
                for c in (0, 1):
                    seq.append((e.Ev[c][v], e.Ev[c ^ tr][w]))
        e.lex_chain(seq, ('exchange', tuple(src), tr))


def build_matrix(n, shape, order=None):
    O = ORDER.get(n) if order is None else order
    if O is None or shape not in O or set(O) != all_matrices(n) or len(set(O)) != len(O):
        raise RootError('not a root matrix: %r' % (shape,))
    p, q, r, s = shape
    e = Enc(n, compact=True)
    e.degrees()
    e.normal_form()
    e.total_degree_3()
    ofs = [0, p, p + q, p + q + r, n]
    cells = [list(range(ofs[i], ofs[i + 1])) for i in range(4)]
    P, Q, R, S = [sum(1 << v for v in c) for c in cells]
    for c, X in ((0, P | Q), (0, R | S), (1, P | R), (1, Q | S)):
        e.cur = 'cells'                               # rows 1-good, columns 2-good
        for v in range(n):
            if X >> v & 1:
                e.not_M(v, c, X & ~(1 << v))
        e.cur = 'cellbad'                             # Lemma 7
        e.add(e.B(1 - c, X))
    e.no_majority_partition()
    e.lemma7()
    e.cur = 'extremal'
    me = O.index(shape)
    W1, W2, V1, V2 = P | R, Q | S, P | Q, R | S
    for X in range(1, e.full, 2):
        Y = e.full & ~X
        for c, (Z1, Z2) in ((0, (W1, W2)), (1, (V1, V2))):
            m = ((pc(X & Z1), pc(X & Z2)), (pc(Y & Z1), pc(Y & Z2)))
            if min(m[0] + m[1]) == 0 or O.index(canon(m)) < me:
                if pc(Y) < 2:
                    e.add(e.B(c, X))
                else:
                    e.add(e.B(c, X), e.B(c, Y))
    e.monotone()
    e.order_cells(cells, True)
    if shape in SYMMETRIC:
        use_exchanges(e, cells, shape)
    return e


def build_all(n):
    if n not in (7, 8):
        raise RootError('all:n is defined for n = 7, 8')
    e = Enc(n, compact=False)
    e.degrees()
    e.normal_form()
    if n == 8:
        e.total_degree_3()
    e.no_majority_partition()
    if n == 8:
        e.lemma7()
    e.monotone()
    e.order_cells([list(range(n))], False)
    return e


def build(root):
    t = root.split(':')
    try:
        if t[0] == 'all' and len(t) == 2:
            return build_all(int(t[1]))
        if t[0] == 'mat' and len(t) == 3:
            return build_matrix(int(t[1]), tuple(int(k) for k in t[2].split(',')))
    except ValueError:
        pass
    raise RootError('unknown root %r' % root)


if __name__ == '__main__':
    with open(sys.argv[2], 'wb') as f:
        f.write(build(sys.argv[1]).text())
