import math, numpy as np
ps=np.arange(1,1000)/1000.0
def hv(d):
    g=(1-ps)**d + d*ps*(1-ps)**(d-1)
    return np.minimum(1.0, ps+(1-ps)*g)
D=200
H=np.array([hv(d) for d in range(0,D)])
P=np.cumsum(H,axis=0)  # P[t] = sum_{d=0}^t
def Ssum(top): return P[top]-P[2]
for q in range(3,25):
    bad=[]
    for m in range(2,61):
        for a in range(0,2*m+1):
            if q>=3 and a>=a+0 and False: pass
            top=4*q-6+math.ceil(3*a/m)
            best=np.min(a+m*Ssum(top))
            if not best < m*(q+a): bad.append((m,a))
    # large m check
    c1=np.min(1/3+Ssum(4*q-5)) < q+1
    print(q, 'a=0 bad' if any(a==0 for m,a in bad) else '', 'bad a>0:', sorted(set(a for m,a in bad if a>0))[:10], 'c1large', c1)
print('debug')
q=3
for m in range(2,8):
  for a in range(0,2*m+1):
    top=4*q-6+math.ceil(3*a/m); best=np.min(a+m*Ssum(top))
    if not best< m*(q+a): print(m,a,top,best,m*(q+a))
