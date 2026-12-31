import sys, networkx as nx
from pysat.solvers import Cadical153
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core_lib import conflict_graph, core
K=20
res={'nocore':0,'col':0,'UNCOL':0}; sizes=[]
for line in sys.stdin:
    G=nx.from_graph6_bytes(line.strip().encode())
    E,adj=conflict_graph(G); C=sorted(core(adj,K))
    if not C: res['nocore']+=1; continue
    sizes.append(len(C))
    ix={e:i for i,e in enumerate(C)}
    var=lambda i,c: i*K+c+1
    s=Cadical153()
    for i in range(len(C)): s.add_clause([var(i,c) for c in range(K)])
    for a in C:
        for b in adj[a]:
            if b in ix and a<b:
                for c in range(K): s.add_clause([-var(ix[a],c),-var(ix[b],c)])
    if s.solve(): res['col']+=1
    else: res['UNCOL']+=1; print("UNCOLORABLE", line.strip())
print(res, "coresizes", sorted(set(sizes)))
