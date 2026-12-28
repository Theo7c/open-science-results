"""Second code path: full Markov chain on labelled lineages. No EPPF recursion, no shared code.
State = (frozenset of live lineages, each a frozenset of individuals; set of closed classes). For atoms (x,w) event rates come from
coin flipping: at rate w/x^2 every lineage takes part w.p. x (x>0); x=0: each pair at rate w."""
from fractions import Fraction as F
from itertools import combinations
def law(n,theta,atoms):
    dist={(frozenset(frozenset([i]) for i in range(1,n+1)),frozenset()):F(1)}; out={}
    while dist:
        new={}
        for (live,done),pr in dist.items():
            if not live: out[done]=out.get(done,0)+pr; continue
            ev=[]; l=list(live); k=len(l)
            for y in l: ev.append((F(theta)/2,(live-{y},done|{y})))
            for m in range(2,k+1):
                rate=sum((F(w) if m==2 else F(0)) if x==0 else F(w)/F(x)**2*F(x)**m*(1-F(x))**(k-m) for x,w in atoms)
                if rate:
                    for S in combinations(l,m): ev.append((rate,((live-set(S))|{frozenset().union(*S)},done)))
            tot=sum(e[0] for e in ev)
            for q,s in ev: new[s]=new.get(s,0)+pr*q/tot
        dist=new
    return out
def blocks(*bs): return frozenset(frozenset(b) for b in bs)
if __name__=='__main__':
    A=law(6,1,[(F(1,2),1)]); print('total',sum(A.values()),'3633/2554 reproduced:',A[blocks((1,2,3,6),(4,5))]/A[blocks((1,2,3),(4,5,6))])
    for th,at in ((1,[(F(1,2),1)]),(F(2,9),[(0,1),(F(4,5),3)]),(40,[(F(1,13),1),(1,F(1,2))]),(F(5,3),[(0,2)])):
        A=law(6,th,at); lo=None; cnt=0
        base={frozenset(b-{6} for b in p if b!={6}) for p in A}
        for pi in base:
            for B in pi:
                for J in pi:
                    if len(J)==1 and J!=B:
                        up=A.get((pi-{B})|{B|{6}},F(0)); dn=A.get((pi-{J})|{J|{6}},F(0)); cnt+=1
                        assert up>=len(B)*dn
                        if len(B)>1 and dn: v=up/(len(B)*dn); lo=v if lo is None else min(lo,v)
        print('theta',th,'atoms',[(str(x),str(w)) for x,w in at],'labelled (pi,B,j) at n=6:',cnt,'all hold; min ratio |B|>=2:',lo,float(lo))
    from exact import Exact
    A=law(6,F(2,9),[(0,1),(F(4,5),3)]); E=Exact(F(2,9),[(0,1),(F(4,5),3)])
    print('direct chain == recursion on all partitions of [6]:',len(A),all(v==E.p(*map(len,p)) for p,v in A.items()))
