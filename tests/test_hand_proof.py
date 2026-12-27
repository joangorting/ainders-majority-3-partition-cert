#!/usr/bin/env python3
"""Checks the hand proof that the 11-vertex graph has no majority 3-partition (Proposition 2).

1. The adjacency table of the paper, typed in below, is the graph in graph/graph11.txt.
2. Each deduction of the proof holds: among all maps to three classes with u in A and v in B,
   no map satisfies the hypotheses of a step and the conditions named in it but not its conclusion.
Usage: test_hand_proof.py
"""
import os
import sys
from itertools import product

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for d in ('tools',):
    sys.path.insert(0, os.path.join(ROOT, d))
import verify      # noqa: E402

need = verify.need
LABEL = dict(u=1, v=8, x1=0, x2=2, x3=6, y1=7, y2=10, s=3, t1=4, t2=5, w=9)
TABLE = {  # vertex: (neighbours in colour 1, neighbours in colour 2, max same-class 1, max same-class 2)
    'u': ('v', 'x1 x2 x3 y1 y2 t1 t2', 0, 3), 'v': ('u x1 x2 x3 s t1 t2', 'w', 3, 0),
    'x1': ('v y1 y2', 'u', 1, 0), 'x2': ('v y1 y2', 'u', 1, 0), 'x3': ('v y1 y2', 'u', 1, 0),
    'y1': ('x1 x2 x3 s t2', 'u', 2, 0), 'y2': ('x1 x2 x3 s t1', 'u', 2, 0),
    's': ('v w y1 y2', 't1 t2', 2, 1), 't1': ('v t2 y2', 'u s w', 1, 1), 't2': ('v t1 y1', 'u s w', 1, 1),
    'w': ('s', 'v t1 t2', 0, 1)}


def main():
    n, edges = verify.read_graph(os.path.join(ROOT, 'graph', 'graph11.txt'))
    typed = {}
    for z, row in TABLE.items():
        for c in (0, 1):
            names = row[c].split()
            need(row[2 + c] == len(names) // 2, 'wrong maximum in the table')
            for y in names:
                i, j = sorted((LABEL[z], LABEL[y]))
                typed.setdefault((i, j), []).append(c + 1)
    need(all(len(t) == 2 and t[0] == t[1] for t in typed.values()), 'the table is not symmetric')
    need({k: t[0] for k, t in typed.items()} == edges and n == 11, 'the table is not the graph')
    print('the table of the paper is the graph in graph11.txt')
    names = list(TABLE)
    count = 0
    for values in product('ABC', repeat=9):
        P = dict(zip(names, ('A', 'B') + values))

        def ok(z, c):
            return sum(P[y] == P[z] for y in TABLE[z][c - 1].split()) <= TABLE[z][1 + c]

        def step(name, hypotheses, conclusion):
            need(conclusion or not hypotheses, 'step %s fails for %s' % (name, P))
        xs, ys, ts = [P['x1'], P['x2'], P['x3']], [P['y1'], P['y2']], [P['t1'], P['t2']]
        sep = all(ok(z, 2) for z in ('v', 'x1', 'x2', 'x3', 'y1', 'y2')) and ok('w', 1)
        step('separated', sep, 'A' not in xs + ys and P['w'] != 'B' and P['s'] != P['w'])
        if not sep:
            continue
        count += 1
        star = ok('t1', 2) and ok('t2', 2)
        step('(*)', star and P['s'] != 'B', 'A' not in ts)
        x_ok = all(ok(z, 1) for z in ('x1', 'x2', 'x3'))
        if ys == ['C', 'C']:
            step('1a', x_ok, xs == ['B'] * 3)
            step('1b', xs == ['B'] * 3 and ok('v', 1), 'B' not in ts + [P['s']])
            step('1c', 'B' not in ts + [P['s']] and star, ts == ['C', 'C'])
            step('1d', ts == ['C', 'C'] and ok('t1', 1), False)
        else:
            step('2a', x_ok, xs == ['C'] * 3)
            step('2b', xs == ['C'] * 3 and ok('y1', 1) and ok('y2', 1), ys == ['B', 'B'])
            step('2c', ys == ['B', 'B'] and ok('s', 1) and ok('t1', 1) and ok('t2', 1), 'B' not in ts + [P['s']])
            step('2d', 'B' not in ts + [P['s']] and star, ts == ['C', 'C'])
            step('2e', ts == ['C', 'C'] and P['s'] != 'B' and ok('s', 2) and ok('w', 2), P['s'] == P['w'] == 'A')
    print('every step of the proof holds (%d maps satisfy the first conditions)' % count)
    print('HAND PROOF TEST PASSED')


if __name__ == '__main__':
    try:
        main()
    except verify.Failure as e:
        print('FAILED:', e)
        sys.exit(1)
