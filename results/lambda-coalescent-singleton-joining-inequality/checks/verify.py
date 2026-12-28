"""Exact check of Lemma, Theorem, and the two exact expansions behind the proof; Lambda/theta not used in the search."""
from exact import *
from baseline_parts import parts
def rem(c,i,new): return c[:i]+((new,) if new else ())+c[i+1:]
def cm(E,n,c):
    for i,v in enumerate(c):
        if v==1: yield E.r,n-1,rem(c,i,0)
        for m in range(2,v+1): yield E.lam(n,m)*comb(v,m),n-m+1,rem(c,i,v-m+1)
def h(E,j): return E.lam(j+2,2)
def L(E,a,c): N=a+1+sum(c); return E.r*E.p(a+1,*c)-F(a,2)*h(E,N-1)*E.p(a,1,*c)
def D(E,b,c): return E.p(b+1,1,*c)-b*E.p(b,2,*c)
def Lexp(E,a,c):
    N=a+1+sum(c); H=h(E,N-1); hh=lambda j:h(E,j)
    t=sum(k*(L(E,a,d)+F(a,2)*(hh(M-1)-H)*E.p(a,1,*d)) for k,M,d in cm(E,N,c))
    if a==1: return t+E.r*(hh(N-2)-H)*E.p(1,*c)
    t+=E.r*F(a,2)*(hh(N-2)-H)*E.p(a,*c)+E.r*E.lam(N,a+1)*E.p(1,*c)
    for m in range(2,a+1):
        q=a+1-m; k=E.lam(N,m)*comb(a,m)
        t+=k*F(a,q)*(L(E,q,c)+F(q,2)*(hh(N-m)-H)*E.p(q,1,*c))
        if m>2: t+=E.r*k/q*E.p(q+1,*c)
    return t
def Dexp(E,b,c):
    n=b+2+sum(c); t=sum(k*D(E,b,d) for k,M,d in cm(E,n,c))+L(E,b,c)+E.lam(n,b+1)*E.p(1,1,*c)
    for m in range(2,b+1):
        q=b+1-m; k=E.lam(n,m)*comb(b,m); t+=k*F(b,q)*D(E,q,c)
        if m>2: t+=k/q*E.p(q+1,1,*c)
    return t
Ls=[('atom 3/7',dict(atoms=[(F(3,7),1)])),('0:1/9,1/11:2,5/6:1/3',dict(atoms=[(0,F(1,9)),(F(1,11),2),(F(5,6),F(1,3))])),
 ('K+star',dict(atoms=[(0,1),(1,F(7,2))])),('star',dict(atoms=[(1,1)])),('Kingman',dict(atoms=[(0,1)])),
 ('Beta(1/2,3/2)',dict(beta=(F(1,2),F(3,2)))),('Beta(3,2)',dict(beta=(3,2))),('Beta(1/5,9/5)+atom1',dict(beta=(F(1,5),F(9,5)),atoms=[(1,F(1,4))]))]
if __name__=='__main__':
    NM=11
    for name,kw in Ls:
        for th in (F(1,1000),F(13,10),F(500)):
            E=Exact(th,**kw); nl=nd=0; ok=True; eqL=eqD=0
            for s in range(0,NM-1):
                for c in (parts(s) if s else [()]):
                    for a in range(1,NM-s):          # N=a+1+s<=NM
                        x=L(E,a,c); ok&= x>=0 and E.rho(a+1+s)*x==Lexp(E,a,c); nl+=1; eqL+= x==0
                    for b in range(2,NM-1-s):        # n=b+2+s<=NM
                        x=D(E,b,c); ok&= x>=0 and E.rho(b+2+s)*x==Dexp(E,b,c); nd+=1
                        eqD+= x==0 and E.p(b,1,*c)>0
            print(f'{name:22s} theta={str(th):7s} n<={NM} lemma cases {nl} theorem cases(b>=2) {nd} signs and expansions exact: {ok}; zeros L {eqL}, D with P(pi)>0 {eqD}',flush=True)
