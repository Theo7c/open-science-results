"""Vectorised float search. argv: nmax, npar, seed, mode(random|local)"""
import sys,numpy as np,time
from math import comb
sys.path.insert(0,'.')
def parts(n,m=None):
    m=m or n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for q in parts(n-k,k): yield (k,)+q
def table(X,W,theta,nmax):
    """X,W: (npar,natoms); returns dict composition-> array"""
    r=theta/2; P={(1,):np.ones(len(theta))}
    for n in range(2,nmax+1):
        lam=[None,None]+[np.sum(W*X**(m-2)*(1-X)**(n-m),axis=1) for m in range(2,n+1)]
        rho=sum(comb(n,m)*lam[m] for m in range(2,n+1))+n*r
        for c in parts(n):
            t=0.; seen=set()
            for j,v in enumerate(c):
                if v in seen: continue
                seen.add(v); mult=c.count(v)
                if v==1: t=t+mult*r*P[c[:j]+c[j+1:]]
                for m in range(2,v+1):
                    t=t+mult*comb(v,m)*lam[m]*P[tuple(sorted(c[:j]+(v-m+1,)+c[j+1:],reverse=True))]
            P[c]=t/rho
    return P
def ratios(P,nmax):
    for n in range(4,nmax+1):
        for c in parts(n-1):
            if c[-1]!=1: continue
            rest=c[:-1]
            for b in sorted(set(rest)):
                if b<2: continue
                o=list(rest); o.remove(b)
                up=tuple(sorted(o+[b+1,1],reverse=True)); dn=tuple(sorted(o+[b,2],reverse=True))
                yield n,b,tuple(o),P[up]/(b*P[dn])
def sample(rng,N,K=3):
    X=rng.random((N,K)); u=rng.random((N,K))
    X=np.where(u<.2,0,np.where(u<.3,1,np.where(u<.5,X**6,np.where(u<.65,1-X**4,X))))
    W=10**rng.uniform(-5,3,(N,K)); k=rng.integers(1,K+1,N); W*= (np.arange(K)<k[:,None])
    return X,W/W.sum(1,keepdims=True),10**rng.uniform(-6,6,N)
if __name__=='__main__':
    nmax,N,seed=map(int,sys.argv[1:4]); rng=np.random.default_rng(seed); t0=time.time()
    X,W,th=sample(rng,N); P=table(X,W,th,nmax)
    print('nmax',nmax,'npar',N,'seed',seed); tot=0; res=[]
    nonK=(W*X).sum(1)>1e-3      # away from Kingman: excess measured separately
    for n,b,o,R in ratios(P,nmax):
        tot+=N; R=np.where(np.isfinite(R),R,np.inf); i=R.argmin(); Q=np.where(nonK,R,np.inf); k=Q.argmin()
        res.append((R[i],n,b,o,i,Q[k],k))
    print('cases',tot,'shapes',len(res),'violations(<1-1e-9):',sum(x[0]<1-1e-9 for x in res))
    for key,lab in((0,'overall'),(5,'non-Kingman')):
        print('lowest',lab)
        for x in sorted(res,key=lambda x:x[key])[:12]:
            i=x[4] if key==0 else x[6]
            print(f'  R={x[key]:.12f} n={x[1]} b={x[2]} c={x[3]} theta={th[i]:.3e} X={X[i].round(5)} W={W[i]}')
    print('sec',round(time.time()-t0,1))
