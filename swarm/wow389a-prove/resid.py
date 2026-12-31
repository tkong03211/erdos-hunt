import math, numpy as np
ps=np.arange(1,2000)/2000.0
def hv(d):
    if d<=2: return np.ones_like(ps)
    g=(1-ps)**d + d*ps*(1-ps)**(d-1); return np.minimum(1.0, ps+(1-ps)*g)
# worst-case packed sequence for (q,m,a): a vertices deg<=2, then n-a = 4k-a with k=a+m(q-2) vertices at degrees 3,3..(m each)
def worst(q,m,a):
    k=a+m*(q-2); n=4*k; degs=[1]*a; d=3
    while len(degs)<n:
        degs+= [d]*min(m,n-len(degs)); d+=1
    F=float(np.min(sum(hv(x) for x in degs)))
    return n, F, m*(q+a), max(degs)
for m in (2,3,4,8):
  row=[]
  for q in range(3,20):
    surv=[a for a in range(0,min(2*m,q*m)+1) if (lambda r: r[1]>=r[2])(worst(q,m,a))]
    row.append((q,surv))
  print('m',m,[(q,s) for q,s in row if s])
