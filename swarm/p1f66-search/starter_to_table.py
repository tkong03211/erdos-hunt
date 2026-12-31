#!/usr/bin/env python3
"""Convert a starter in Z_n (line 'SOL x,y x,y ...') to an explicit edge colouring of K_{n+1}.
Vertex x in Z_n -> x, infinity -> n.  F_i = {{x+i,y+i} : {x,y} in S} u {{i, inf}} gets colour i.
Usage: starter_to_table.py n 'SOL ...' > table.txt"""
import sys

n = int(sys.argv[1])
toks = sys.argv[2].split()
assert toks[0] == 'SOL'
S = [tuple(map(int, t.split(','))) for t in toks[1:]]
col = {}
for i in range(n):
    for (x, y) in S + [(0, n)]:
        a = (x + i) % n
        b = n if y == n else (y + i) % n
        e = (min(a, b), max(a, b))
        assert e not in col, f"edge {e} coloured twice"
        col[e] = i
assert len(col) == (n + 1) * n // 2
print(f"# starter-induced 1-factorization of K_{n+1} over Z_{n} u {{inf={n}}}")
print("# starter: " + ' '.join(f"{x},{y}" for x, y in S))
for (u, v), c in sorted(col.items()):
    print(u, v, c)
