# SB-10: EXACT mean of each estimator for five equal-weight tiny squares (rational arithmetic). 29 Dec 2026.
# Written separately from the reviewer's enumeration. Condition on the square of the centre point and of the others.
# Others sharing a square tie to leading order: broken by independent uniform x-ranks and y-ranks (all permutations averaged).
# Points sharing the centre's square: all N there = independent uniforms, mean 0 (PROOF.md Theorem 1). If exactly k others are
# there, the k-th distance is the largest of their 2k offsets: counts are k-1 (that coordinate) and k (the other); eq. (9): k and k.
from fractions import Fraction as F
from itertools import product, permutations
H=lambda n: sum((F(1,i) for i in range(1,n)),F(0))        # psi(n) + Euler's constant
def ranks(sq):                                            # all ways to order points inside each shared square
    g={}
    for j,s in enumerate(sq): g.setdefault(s,[]).append(j)
    for ps in product(*[list(permutations(range(len(v)))) for v in g.values()]):
        r=[0]*len(sq)
        for v,p in zip(g.values(),ps):
            for j,q in zip(v,p): r[j]=q
        yield r
def mean(c,N,k):
    t1=t2=F(0); gap=10**9
    for i in range(5):
        lv=sorted({abs(c[j][m]-c[i][m]) for j in range(5) if j!=i for m in (0,1)}|{0}); assert len(lv)==9,"tie"
        gap=min(gap,min(b-a for a,b in zip(lv,lv[1:])))
        for sq in product(range(5),repeat=N-1):
            s=sq.count(i)
            if s==N-1: continue
            if s>=k:
                assert s==k                               # only case that arises for (3,1) and (4,2)
                t1+=H(k)+H(N)-H(k)-H(k+1); t2+=H(k)-F(1,k)+H(N)-2*H(k); continue
            a1=a2=F(0); n=0
            R=list(ranks(sq))
            for rx in R:
                for ry in R:
                    x=[(abs(c[q][0]-c[i][0]),rx[j]) for j,q in enumerate(sq)]; y=[(abs(c[q][1]-c[i][1]),ry[j]) for j,q in enumerate(sq)]
                    o=sorted(range(N-1),key=lambda j:max(x[j],y[j])); e=max(x[o[k-1]],y[o[k-1]])
                    ex=max(x[j] for j in o[:k]); ey=max(y[j] for j in o[:k])
                    a1+=H(k)+H(N)-H(sum(v<e for v in x)+1)-H(sum(v<e for v in y)+1)
                    a2+=H(k)-F(1,k)+H(N)-H(sum(v<=ex for v in x))-H(sum(v<=ey for v in y)); n+=1
            t1+=a1/n; t2+=a2/n
    return t1/5**N,t2/5**N,gap
L=[("reviewer (3,1) I2",3,1,[(590,-163),(314,916),(894,591),(1628,776),(664,1764)]),
("reviewer (4,2) I1",4,2,[(596,364),(420,73),(399,870),(225,462),(108,113)]),
("reviewer (4,2) I2",4,2,[(642,708),(185,610),(876,546),(456,397),(629,495)]),
("negative.py (4,2) I1, simulated -0.01763",4,2,[(591,356),(424,65),(392,878),(221,474),(103,109)]),
("negative.py (4,2) I2, simulated -0.03021",4,2,[(634,718),(181,604),(869,555),(444,402),(641,507)]),
("negative.py (3,1) I1, simulated +0.04738",3,1,[(757,750),(773,492),(297,836),(256,418),(636,66)]),
("negative.py (3,1) I2, simulated +0.00015",3,1,[(563,356),(66,777),(795,792),(401,816),(601,904)])]
for n,N,k,c in L:
    try: a,b,g=mean(c,N,k)
    except AssertionError: print(f"{n}: skipped, two offsets tie, method does not apply"); continue
    print(f"{n}: I1={a} ({float(a):+.5f}) I2={b} ({float(b):+.5f}); squares narrower than {g/2000}")
