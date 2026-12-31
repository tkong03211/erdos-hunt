import sys, numpy as np, networkx as nx, itertools
ps=np.arange(1,1000)/1000.0
def hv(d):
    if d<=2: return np.ones_like(ps)
    g=(1-ps)**d + d*ps*(1-ps)**(d-1)
    return np.minimum(1.0, ps+(1-ps)*g)
def F(degs): return float(np.min(sum(hv(d) for d in degs)))
def g2(G):
    n=G.number_of_nodes(); nb=[sum(1<<u for u in G[v]) for v in range(n)]
    best=n
    for D in range(1<<n):
        s=bin(D).count('1')
        if s>=best: continue
        if all((D>>v)&1 or bin(nb[v]&D).count('1')>=2 for v in range(n)): best=s
    return best
worst=-99
for line in sys.stdin:
    G=nx.from_graph6_bytes(line.strip().encode()); degs=[d for _,d in G.degree()]
    f=F(degs); g=g2(G); worst=max(worst,g-f)
    if g>f+1e-9: print('VIOLATION',line.strip(),g,f)
print('max g2-F',worst)
