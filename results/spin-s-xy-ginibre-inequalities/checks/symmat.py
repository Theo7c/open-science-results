"""K2, K3 for ALL words (not just cyclic classes), as exact int64 matrices.
Sym^n matrices are built from monomials (as in sym.py); the direct V_S(x)V_S
traces come from words.py's letters."""
import numpy as np, sys, time
from sym_core import monos, act
from words import letters, products
def symletters(n):
    M=monos(n); ix={m:i for i,m in enumerate(M)}; out=[]
    for l in range(4):
        A=np.zeros((len(M),len(M)),dtype=np.int64)
        for m in M:
            for k,c in act(l,{m:1}).items(): A[ix[k],ix[m]]+=c
        out.append(A)
    return M,ix,out
L=int(sys.argv[1]); h=L//2
for n in (1,2,3,4,5):
    t0=time.time(); MA,ixA,A=symletters(n); MB,ixB,B=symletters(n-2) if n>=2 else ([],{},None)
    def parts(ls): return products(L-h,ls),products(h,ls)
    UA,VA=parts(A); UD,VD=parts(letters(n))
    if B: UB,VB=parts(B)
    emb=np.array([[ixA[tuple(x+2*(j==z) for j,x in enumerate(m))] for m in MB] for z in range(4)]) if B else None
    k2=k3=neg=0
    for u in range(len(UA)):
        dA=np.einsum('ij,vji->vi',UA[u],VA); tA=dA.sum(1); tB=0
        if B:
            dB=np.einsum('ij,vji->vi',UB[u],VB); tB=dB.sum(1)
            for z in range(4): k3+=int((dA[:,emb[z]]<dB).sum())
        T=np.einsum('ij,vji->v',UD[u],VD)
        k2+=int((T!=2**L*(tA-tB)).sum()); neg+=int((T<0).sum())
    print(f"S={n}/2 L={L} words={4**L} K2 mismatches={k2} K3 violations={k3} negative={neg} t={time.time()-t0:.1f}s",flush=True)
