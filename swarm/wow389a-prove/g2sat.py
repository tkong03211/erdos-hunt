import networkx as nx, random, sys
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
def gamma2(G):
    idx={v:i+1 for i,v in enumerate(G)}
    w=WCNF()
    for v in G:
        N=[idx[u] for u in G[v]]
        w.append([idx[v]]+N)
        for u in N: w.append([idx[v]]+[x for x in N if x!=u])
        w.append([-idx[v]],weight=1)
    with RC2(w) as r:
        mdl=r.compute(); return sum(1 for x in mdl if x>0)
def stats(G,mode='ceil'):
    n=G.number_of_nodes(); degs=sorted(d for _,d in G.degree())
    from collections import Counter
    m=max(Counter(degs).values()); a=sum(1 for d in degs if d<=2)
    k=(n+3)//4 if mode=='ceil' else max(1,n//4)
    q=degs[k-1]; return dict(n=n,m=m,q=q,a=a,rhs=m*(q+a)-1)
def realize(seq,seed):
    rnd=random.Random(seed)
    while True:
        G=nx.random_degree_sequence_graph(seq,seed=rnd.randrange(10**9),tries=50)
        if nx.is_connected(G): return G
def climb(seq,iters,seed):
    rnd=random.Random(seed); G=realize(seq,seed); g=gamma2(G); best=g
    for it in range(iters):
        H=G.copy()
        nx.double_edge_swap(H,nswap=1,max_tries=100,seed=rnd.randrange(10**9))
        if not nx.is_connected(H): continue
        gh=gamma2(H)
        if gh>=g: G,g=H,gh
        best=max(best,g)
    return G,best
if __name__=='__main__':
    q=int(sys.argv[1]); m=int(sys.argv[2]); iters=int(sys.argv[3])
    seq=[d for d in range(3,4*q-5) for _ in range(m)]
    G,b=climb(seq,iters,1)
    print('q',q,'m',m,'n',len(seq),stats(G),'g2',b,'need',m*q)
