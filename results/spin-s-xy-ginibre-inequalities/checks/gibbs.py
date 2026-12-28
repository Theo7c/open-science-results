"""Physical inequalities (floating point): <A;B>_s - <A><B> for A=prod S^1, B=prod S^1
(expect >=0) or prod S^3 (expect <=0), random nonneg couplings on all subsets, mixed spins.
Independent of the proof: plain Gibbs states, standard spin matrices."""
import numpy as np, itertools
rng=np.random.default_rng(20261228)
def sp(d):
    s=(d-1)/2; m=s-np.arange(d); p=np.diag(np.sqrt(s*(s+1)-m[1:]*(m[1:]+1)),1); return (p+p.T)/2,np.diag(m)
def prod(ds,A,i):
    M=np.eye(1)
    for x,d in enumerate(ds): M=np.kron(M,sp(d)[i] if x in A else np.eye(d))
    return M
for ds in [(3,),(3,3),(4,4),(5,5),(2,3,4),(3,3,3)]:
    subs=[A for r in range(1,len(ds)+1) for A in itertools.combinations(range(len(ds)),r)]
    O=[[prod(ds,A,i) for A in subs] for i in (0,1)]; lo=9e9; hi=-9e9; R=60
    for r in range(R):
        J=rng.exponential(1,(2,len(subs)))*(rng.random((2,len(subs)))<.6)*10**rng.uniform(-1.5,.7)
        e,v=np.linalg.eigh(-sum(J[i][a]*O[i][a] for i in(0,1) for a in range(len(subs)))); e-=e[0]
        Z=np.exp(-e).sum(); W=[[v.T@o@v for o in O[i]] for i in(0,1)]
        av=[[(np.exp(-e)*np.diag(w)).sum()/Z for w in W[i]] for i in(0,1)]
        for s in (0,.2,.5):
            K=np.exp(-s*e)[None,:]*np.exp(-(1-s)*e)[:,None]
            for a in range(len(subs)):
                for b in range(len(subs)):
                    lo=min(lo,(W[0][a]*W[0][b].T*K).sum()/Z-av[0][a]*av[0][b])
                    hi=max(hi,(W[0][a]*W[1][b].T*K).sum()/Z-av[0][a]*av[1][b])
    print(f"dims={ds} models={R} min(11)={lo:.3e} max(13)={hi:.3e}",flush=True)
