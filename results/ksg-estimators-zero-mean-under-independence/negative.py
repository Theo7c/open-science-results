# SB-10: can one estimator have a NEGATIVE mean for a law with densities? Second code, 29 Dec 2026.
# Laws: equal-weight mixtures of 5 tiny squares with centres on a permutation-like pattern. Search on one seed, confirm on fresh seeds.
import numpy as np, sys
from math import sqrt
H=np.concatenate([[0],np.cumsum(1/np.arange(1,40))]); psi=lambda n: H[n-1]     # psi up to the Euler constant, which cancels
def est(x,y,k):
    n,N=x.shape; o1=np.zeros(n); o2=np.zeros(n)
    for i in range(N):
        a=np.abs(np.delete(x,i,1)-x[:,[i]]); b=np.abs(np.delete(y,i,1)-y[:,[i]]); d=np.maximum(a,b)
        idx=np.argsort(d,1)[:,:k]; e=np.take_along_axis(d,idx,1)[:,-1:]
        o1+=psi(k)+psi(N)-psi((a<e).sum(1)+1)-psi((b<e).sum(1)+1)
        ex=np.take_along_axis(a,idx,1).max(1,keepdims=True); ey=np.take_along_axis(b,idx,1).max(1,keepdims=True)
        o2+=psi(k)-1/k+psi(N)-psi((a<=ex).sum(1))-psi((b<=ey).sum(1))
    return o1/N,o2/N
def draw(c,N,n,rng,w=1e-3):
    j=rng.integers(len(c),size=(n,N)); return c[j,0]+w*rng.random((n,N)), c[j,1]+w*rng.random((n,N))
N,k=int(sys.argv[1]),int(sys.argv[2]); rng=np.random.default_rng(100*N+k)
best=[(9,None),(9,None)]
for t in range(1500):
    c=rng.integers(0,1000,size=(5,2))/1000
    o=est(*draw(c,N,1500,rng),k)
    for m in (0,1):
        v=o[m].mean()
        if v<best[m][0]: best[m]=(v,c)
for m in (0,1):
    c=best[m][1]; r=np.random.default_rng(777+m); V=np.concatenate([est(*draw(c,N,50000,r),k)[m] for _ in range(8)])
    print(f"N={N} k={k} I{m+1}: fresh mean {V.mean():+.5f} se {V.std()/sqrt(len(V)):.5f} centres {c.tolist()}",flush=True)
r=np.random.default_rng(5); x,y=r.random((200000,N)),r.random((200000,N)); o=est(x,y,k)
print(f"N={N} k={k} control independent: {o[0].mean():+.5f} {o[1].mean():+.5f}; se {o[0].std()/447:.5f} {o[1].std()/447:.5f}")
