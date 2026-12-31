"""Independent checker (networkx + brute force over subsets) for WOWII 389a quantities.
Usage: python check_nx.py <graph6> [<graph6> ...]
Computes gamma_2 by enumerating subsets by increasing size (itertools.combinations),
and the RHS of the main/ceil/floor statements exactly as in the Lean file.
"""
import sys, itertools
import networkx as nx

def gamma2(G):
    V = list(G.nodes())
    for t in range(0, len(V) + 1):
        for D in itertools.combinations(V, t):
            Ds = set(D)
            if all(v in Ds or sum(1 for u in G[v] if u in Ds) >= 2 for v in V):
                return t, D

def stats(G):
    n = G.number_of_nodes()
    seq = sorted(d for _, d in G.degree())            # List.sort (<=): nondecreasing
    getD = lambda i: seq[i] if 0 <= i < len(seq) else 0
    sortedDegree = lambda k: getD(max(k - 1, 0))       # Nat subtraction k-1
    M = max(seq.count(d) for d in seq)                 # degreeSequenceMultiplicity
    A2 = sum(1 for _, d in G.degree() if d <= 2)
    return dict(n=n, seq=seq, M=M, A2=A2,
                q_main=sortedDegree(n // 4), q_ceil=sortedDegree((n + 3) // 4),
                q_floor=sortedDegree(max(1, n // 4)),
                rhs_main=M * (sortedDegree(n // 4) + A2) - 1,
                rhs_ceil=M * (sortedDegree((n + 3) // 4) + A2) - 1,
                rhs_floor=M * (sortedDegree(max(1, n // 4)) + A2) - 1)

if __name__ == "__main__":
    for g6 in sys.argv[1:]:
        G = nx.from_graph6_bytes(g6.encode())
        s = stats(G)
        g, D = gamma2(G)
        print(g6, "connected" if nx.is_connected(G) else "DISCONNECTED", s, "gamma2=", g, "witness D=", D)
        print("  viol_main:", s["n"] % 4 == 0 and g > s["rhs_main"], " viol_ceil:", g > s["rhs_ceil"],
              " viol_floor:", g > s["rhs_floor"])
