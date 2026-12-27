#!/usr/bin/env python3
"""Lemma 4 of the paper: every 2-edge-coloured graph on 7 vertices has a good 3-set.

The formula is satisfiable if and only if some 2-edge-coloured graph on 7 vertices has
no good 3-set.  It uses no normal form, no degree assumption and no symmetry breaking.
A 3-set is bad iff it contains
  v, u    with vu    of colour c and d_c(v) <= 1, or
  v, u, w with vu, vw of colour c and d_c(v) <= 3.
Usage: good_triple.py OUT.cnf
"""
import sys
from itertools import combinations


def text():
    n, nv, cl = 7, 0, []

    def new():
        nonlocal nv
        nv += 1
        return nv
    E = {}
    for u, v in combinations(range(n), 2):
        for c in (0, 1):
            E[u, v, c] = new()

    def x(u, v, c):
        return E[min(u, v), max(u, v), c]
    for u, v in combinations(range(n), 2):
        cl.append([-x(u, v, 0), -x(u, v, 1)])
    low = {}                                          # low[v,c,d] => d_c(v) <= d
    for v in range(n):
        for c in (0, 1):
            for d in (1, 3):
                t = low[v, c, d] = new()
                for U in combinations([u for u in range(n) if u != v], d + 1):
                    cl.append([-t] + [-x(v, u, c) for u in U])
    one, two = {}, {}
    for v in range(n):
        R = [u for u in range(n) if u != v]
        for c in (0, 1):
            for u in R:
                t = one[v, u, c] = new()
                cl += [[-t, x(v, u, c)], [-t, low[v, c, 1]]]
            for u, w in combinations(R, 2):
                t = two[v, u, w, c] = new()
                cl += [[-t, x(v, u, c)], [-t, x(v, w, c)], [-t, low[v, c, 3]]]
    for S in combinations(range(n), 3):
        k = [one[v, u, c] for v in S for u in S if u != v for c in (0, 1)]
        for v in S:
            a, b = [u for u in S if u != v]
            k += [two[v, a, b, c] for c in (0, 1)]
        cl.append(k)
    return ('p cnf %d %d\n' % (nv, len(cl))
            + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl)).encode()


if __name__ == '__main__':
    with open(sys.argv[1], 'wb') as f:
        f.write(text())
