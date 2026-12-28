"""K1: exhaustive exact traces of all words in X+, X-, Z+, -Z- on V_S (x) V_S.
Integer matrices: 2S^x = x d/dy + y d/dx, 2S^z = x d/dx - y d/dy on degree-2S
polynomials in x,y (similar to the usual matrices, so traces agree).  Letters are
therefore 2 * (spin operators); a word of length L has trace 2^L * (true trace).
A word uv has trace <vec(u^T), vec(v)>; float64 products are exact because a
rigorous bound on every partial sum is checked to be < 2^53."""
import numpy as np, sys, time
def spin(n):
    X = np.zeros((n+1,n+1),dtype=np.int64); Z = np.zeros_like(X)
    for k in range(n+1):            # x^k y^(n-k)
        Z[k,k] = 2*k-n
        if k<n: X[k+1,k] = n-k
        if k>0: X[k-1,k] = k
    return X,Z
def letters(n):
    X,Z = spin(n); I = np.eye(n+1,dtype=np.int64); K=np.kron
    return [K(X,I)+K(I,X), K(X,I)-K(I,X), K(Z,I)+K(I,Z), -(K(Z,I)-K(I,Z))]
def products(L, ls):
    P = np.eye(ls[0].shape[0],dtype=np.int64)[None]
    for _ in range(L): P = np.concatenate([a@P for a in ls])
    return P          # leading letter = most significant base-4 digit
N = ["X+","X-","Z+","(-Z-)"]
def name(i,L): return " ".join(N[(i//4**(L-1-j))%4] for j in range(L))
if __name__=="__main__":
    Lmax=int(sys.argv[1])
    for n in [1,2,3,4]:
        ls=letters(n); d=ls[0].shape[0]
        for L in range(1,Lmax+1):
            t=time.time(); h=L//2
            U=products(L-h,ls).transpose(0,2,1).reshape(-1,d*d); V=products(h,ls).reshape(-1,d*d)
            bound=int(abs(U).max())*int(abs(V).max())*d*d; assert bound<2**53,(n,L,bound)
            Uf=U.astype(float); Vf=V.astype(float).T
            neg=zero=pos=0; mn=None; where=None
            for s in range(0,len(Uf),512):
                T=Uf[s:s+512]@Vf
                neg+=int((T<0).sum()); zero+=int((T==0).sum()); pos+=int((T>0).sum())
                m=T.min()
                if mn is None or m<mn: mn=m; where=(s*len(V)+int(T.argmin()))
            print(f"S={n}/2 L={L} words={4**L} neg={neg} zero={zero} pos={pos} min={int(mn)} {'at '+name(where,L) if mn<0 else ''} t={time.time()-t:.2f}s",flush=True)
