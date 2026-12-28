"""Scaled excess E=(R-1)/s, s = int x dLambda/|Lambda| : catches tiny violations near Kingman and near Kingman+star.
argv: nmax npar seed"""
import sys,numpy as np,time
from search import *
np.seterr(all='ignore')
nmax,N,seed=map(int,sys.argv[1:4]); rng=np.random.default_rng(seed); t0=time.time()
q=N//4
X,W,th=sample(rng,N)
# q: delta0 + eps*delta_x ; q: delta0+ eps delta_x + eps2 delta_1 ; q: K+star + eps delta_x ; q: free
eps=10**rng.uniform(-4,0,N); x=np.where(rng.random(N)<.5,rng.random(N),10**rng.uniform(-3,0,N))
th=10**rng.uniform(-5,5,N)
X[:3*q]=0; W[:3*q]=0; W[:3*q,0]=1; X[:3*q,1]=x[:3*q]; W[:3*q,1]=eps[:3*q]
X[q:3*q,2]=1; W[q:3*q,2]=10**rng.uniform(-4,4,2*q)
P=table(X,W,th,nmax); s=np.minimum(1,(W*X).sum(1)/W.sum(1)); s2=np.where(W[:,1]>0,s,s); res=[]
cnt=0; neg=0
for n,b,o,R in ratios(P,nmax):
    E=(R-1); noise=1e-12
    cnt+=N; neg+=(E<-noise).sum(); S=np.where(s>1e-7,E/s,np.inf); S=np.where(np.isfinite(S),S,np.inf)
    i=S.argmin(); res.append((S[i],E[i],n,b,o,i))
print('nmax',nmax,'npar',N,'seed',seed,'cases',cnt,'E<-1e-12:',neg)
for x_ in sorted(res,key=lambda x:x[0])[:15]:
    i=x_[5]; print(f' (R-1)/s={x_[0]:.4e} R-1={x_[1]:.3e} n={x_[2]} b={x_[3]} c={x_[4]} theta={th[i]:.2e} X={X[i]} W={W[i]}')
print('lowest among family 1 (delta0+eps delta_x):')
res=[]
for n,b,o,R in ratios(P,nmax):
    S=((R-1)/s)[:q]; i=np.nanargmin(S); res.append((S[i],n,b,o,i))
for x_ in sorted(res,key=lambda x:x[0])[:15]:
    i=x_[4]; print(f' {x_[0]:.4e} n={x_[1]} b={x_[2]} c={x_[3]} theta={th[i]:.2e} x={X[i,1]:.4f} eps={W[i,1]:.2e}')
print('sec',round(time.time()-t0,1))
