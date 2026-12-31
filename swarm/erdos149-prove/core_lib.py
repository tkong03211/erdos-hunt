import sys, networkx as nx
from collections import Counter
def conflict_graph(G):
    E=[tuple(e) for e in G.edges()]
    idx={}
    for i,(a,b) in enumerate(E): idx[frozenset((a,b))]=i
    adj=[set() for _ in E]
    for i,(u,v) in enumerate(E):
        S=set(G[u])|set(G[v])
        for x in S:
            for y in G[x]:
                j=idx[frozenset((x,y))]
                if j!=i: adj[i].add(j)
    return E,adj
def core(adj,k):
    alive=set(range(len(adj))); deg={i:len(adj[i]) for i in alive}
    stack=[i for i in alive if deg[i]<k]; removed=set()
    while stack:
        i=stack.pop()
        if i in removed: continue
        removed.add(i)
        for j in adj[i]:
            if j not in removed:
                deg[j]-=1
                if deg[j]<k: stack.append(j)
    return alive-removed
