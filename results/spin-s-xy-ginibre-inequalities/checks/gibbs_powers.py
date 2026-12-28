"""Theorem B with one-site powers (floating point, plain Gibbs states, no use of the proof).
Observables and couplings are S^i_m = prod_x (S^i_x)^{m_x}, 0 <= m_x <= 3, random site spins.
Spins are normalised to norm 1 (S^i/S), which only rescales nonnegative couplings."""
import numpy as np, itertools
rng=np.random.default_rng(2026122802)
def sp(d):
    s=(d-1)/2; m=s-np.arange(d); p=np.diag(np.sqrt(s*(s+1)-m[1:]*(m[1:]+1)),1); return (p+p.T)/2/s,np.diag(m)/s
def op(ds,m,i):
    M=np.eye(1)
    for d,k in zip(ds,m): M=np.kron(M,np.linalg.matrix_power(sp(d)[i],k))
    return M
hi_pow=0; allok=True
for ds in [(3,),(4,),(3,3),(3,4),(4,5),(2,3,4),(3,3,3)]:
    ms=[m for m in itertools.product(range(4),repeat=len(ds)) if any(m)]
    lo=9e9; hi=-9e9; R=40; np_=0
    for r in range(R):
        pick=[ms[i] for i in rng.choice(len(ms),min(len(ms),8),replace=False)]
        O=[[op(ds,m,i) for m in pick] for i in (0,1)]; n=len(pick)
        J=rng.exponential(1,(2,n))*(rng.random((2,n))<.7)*10**rng.uniform(-1,.7)
        e,v=np.linalg.eigh(-sum(J[i][a]*O[i][a] for i in(0,1) for a in range(n))); e-=e[0]
        Z=np.exp(-e).sum(); W=[[v.T@o@v for o in O[i]] for i in(0,1)]
        av=[[(np.exp(-e)*np.diag(w)).sum()/Z for w in W[i]] for i in(0,1)]
        for s in (0,.2,.5):
            K=np.exp(-s*e)[None,:]*np.exp(-(1-s)*e)[:,None]
            for a in range(n):
                for b in range(n):
                    np_+=1
                    lo=min(lo,(W[0][a]*W[0][b].T*K).sum()/Z-av[0][a]*av[0][b])
                    hi=max(hi,(W[0][a]*W[1][b].T*K).sum()/Z-av[0][a]*av[1][b])
    print(f"dims={ds} powers<=3 models={R} pairs={np_} min(11)={lo:.3e} max(13)={hi:.3e}",flush=True)
