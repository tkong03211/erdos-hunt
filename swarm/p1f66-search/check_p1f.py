#!/usr/bin/env python3
r"""Independent checker mirroring formal_conjectures OneFactorization definitions.

Input file: lines "u v c" (0 <= u < v < m, 0 <= c < m-1), one per unordered pair of distinct
vertices of Fin m.  Lines starting with '#' are ignored.  The diagonal values c s(u,u) are
irrelevant to both definitions (IsOneFactorization quantifies over distinct u,v,w; fromRel
excludes loops), so they are not stored.

IsOneFactorization c := forall u v w, u != v -> u != w -> v != w -> c s(u,v) != c s(u,w)
IsPerfectOneFactorization c := IsOneFactorization c /\
   forall i j, i != j -> (fromRel (fun u v => c s(u,v) = i \/ c s(u,v) = j)).Connected
Usage: check_p1f.py FILE [m]   (m defaults to 66)
"""
import sys
from itertools import combinations


def load(path, m):
    col = {}
    for line in open(path):
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        u, v, c = map(int, line.split())
        assert 0 <= u < m and 0 <= v < m and u != v, line
        assert 0 <= c < m - 1, line
        key = frozenset((u, v))
        assert key not in col, f"duplicate edge {line}"
        col[key] = c
    assert len(col) == m * (m - 1) // 2, f"expected {m*(m-1)//2} edges, got {len(col)}"
    return col


def is_one_factorization(col, m):
    for u in range(m):
        seen = {}
        for v in range(m):
            if v == u:
                continue
            c = col[frozenset((u, v))]
            if c in seen:  # c s(u,v) = c s(u,w) with v != w
                return False, (u, seen[c], v)
            seen[c] = v
    return True, None


def connected(m, adj):
    seen = {0}
    stack = [0]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == m


def is_perfect(col, m):
    ok, w = is_one_factorization(col, m)
    if not ok:
        return False, f"not a 1-factorization: witness {w}"
    for i, j in combinations(range(m - 1), 2):  # relation symmetric in i,j
        adj = [[] for _ in range(m)]
        for e, c in col.items():
            if c == i or c == j:
                u, v = tuple(e)
                adj[u].append(v)
                adj[v].append(u)
        if not connected(m, adj):
            return False, f"colours {i},{j}: union not connected"
    return True, "perfect 1-factorization"


if __name__ == '__main__':
    path = sys.argv[1]
    m = int(sys.argv[2]) if len(sys.argv) > 2 else 66
    col = load(path, m)
    ok, msg = is_perfect(col, m)
    print("OK" if ok else "FAIL", msg)
    sys.exit(0 if ok else 1)
