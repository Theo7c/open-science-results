from exact import *
from itertools import permutations
def parts(n,m=None):
    m=m or n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for q in parts(n-k,k): yield (k,)+q
E1=Exact(1,[(F(1,2),1)]); v=E1.p(4,2)/E1.p(3,3); print('p(4,2)/p(3,3) =',v, v==F(3633,2554))
for th in (F(1,3),2,7):
    K=Exact(th,[(0,1)]); ok=all(K.ratio(c[i],c[:i]+c[i+1:][:-1])==1 for n in range(3,11) for c in parts(n-1) if c[-1]==1 for i in range(len(c)-1))
    print('Ewens equality theta',th,'n<=10',ok)
for th in (F(1,3),2,7):
    B=Exact(th,beta=(1,1)); th=F(th)
    print('BS R4,R5,R6 ok', B.p(3,1)/B.p(2,2)==(14+3*th)/4, B.p(3,1,1)/B.p(2,2,1)==(46+9*th)/13, B.p(3,1,1,1)/B.p(2,2,1,1)==3*(163+30*th)/137)
# normalisation and consistency for a mixture
M=Exact(F(3,5),[(0,F(1,3)),(F(2,7),2),(1,F(1,5))])
print('consistency', all(M.p(*c)==M.p(*c,1)+sum(M.p(*(c[:i]+(c[i]+1,)+c[i+1:])) for i in range(len(c))) for n in range(1,9) for c in parts(n)))
