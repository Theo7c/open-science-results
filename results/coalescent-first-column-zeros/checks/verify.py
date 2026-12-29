"""Exact checks for PROOF.md. All arithmetic exact (Fraction or Q(sqrt 241)); no floats decide anything."""
import random, sys, platform
from fractions import Fraction as F
from math import comb
from itertools import product
from lib import *
ok_all=True
def check(name, ok, extra=''):
    global ok_all; ok_all&=bool(ok); print(('PASS ' if ok else 'FAIL ')+name, extra)

class K:
    """a+b*sqrt(241), exact, with exact sign"""
    D=241
    def __init__(s,a=0,b=0): s.a=F(a); s.b=F(b)
    @staticmethod
    def of(x): return x if isinstance(x,K) else K(x)
    def __add__(s,o): o=K.of(o); return K(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __neg__(s): return K(-s.a,-s.b)
    def __sub__(s,o): return s+(-K.of(o))
    def __rsub__(s,o): return K.of(o)-s
    def __mul__(s,o): o=K.of(o); return K(s.a*o.a+K.D*s.b*o.b, s.a*o.b+s.b*o.a)
    __rmul__=__mul__
    def __truediv__(s,o):
        o=K.of(o); n=o.a**2-K.D*o.b**2; return s*K(o.a/n,-o.b/n)
    def __rtruediv__(s,o): return K.of(o)/s
    def __pow__(s,k):
        r=K(1)
        for _ in range(k): r=r*s
        return r
    def sign(s):
        sg=lambda x:(x>0)-(x<0)
        if s.a*s.b>=0: return sg(s.a) or sg(s.b)
        return sg(s.a) if s.a**2>K.D*s.b**2 else sg(s.b)
    def __eq__(s,o): o=K.of(o); return s.a==o.a and s.b==o.b
    def __float__(s): return float(s.a)+float(s.b)*K.D**.5
    def __repr__(s): return f'({s.a} + {s.b}*sqrt241)'
R=K(0,1)
def pos(x): return K.of(x).sign()>0

print('python',platform.python_version(),'argv',sys.argv)
# ---------- 1. baseline ----------
print('\n[1] baseline: known answers')
king=[F(1)]+[F(0)]*9; bs=[F(1,j+1) for j in range(10)]; half=[F(1,2)**j for j in range(10)]
A={}
for nm,m in (('Kingman',king),('Bolthausen-Sznitman',bs),('delta_1/2',half)):
    a,U=first_col_via_U(Qmat(m,9),9); A[nm]=a; print(' ',nm,[str(x) for x in a])
    check(nm+' two routes agree (Lemma 2.5 recursion vs left eigenvector)', all(left_row(Qmat(m,9),i)[0]==a[i-1] for i in range(2,10)))
    check(nm+' a1,a2,a3 = 1,-1,1/2', a[:3]==[1,-1,F(1,2)])
check('Kingman a4 = -1/5, psi_9=0', A['Kingman'][3]==F(-1,5) and 0 not in A['Kingman'])
check('Bolthausen-Sznitman psi_9=0', 0 not in A['Bolthausen-Sznitman'])
check('delta_1/2: a5=a7=a9=0, no other zero', [i+1 for i,x in enumerate(A['delta_1/2']) if x==0]==[5,7,9])

# ---------- 2. a4 formula, including simultaneous mergers ----------
print('\n[2] a4 = -(l42 + l422)/(lam4-lam2)')
def xi_Q(points, n):
    """points: list of (weight, (x1,x2,..)), sum x<=1; brute-force paintbox enumeration.
    returns Q, l42 (one given pair merges, other two single), l422 ({12}{34})"""
    Q=[[F(0)]*(n+1) for _ in range(n+1)]; l42=l422=F(0)
    for w,x in points:
        dust=1-sum(x); p=list(x)+[dust]; d=len(x)
        for k in range(2,n+1):
            for c in product(range(d+1),repeat=k):
                pr=w
                for i in c: pr*=p[i]
                boxes=[i for i in c if i<d]; j=len(set(boxes))+k-len(boxes)
                if j<k: Q[k][j]+=pr
                if k==4 and j==3 and c[0]==c[1]<d: l42+=pr
                if k==4 and j==2 and c[0]==c[1]<d and c[2]==c[3]<d and c[0]!=c[2]: l422+=pr
    for k in range(2,n+1): Q[k][k]=-sum(Q[k][1:k])
    return Q,l42,l422
rng=random.Random(20261229)
for nm,m in (('Kingman',king),('Bolthausen-Sznitman',bs),('delta_1/2',half)):
    Q=Qmat(m,4); a=left_row(Q,4)[0]
    check(nm, a==-rate(m,4,2)/(Q[2][2]-Q[4][4]), str(a))
for t in range(5):
    at=[F(rng.randint(1,99),100) for _ in range(4)]; w=[F(rng.randint(1,50),50) for _ in range(4)]
    m=moments(at,w,4); Q=Qmat(m,4); a=left_row(Q,4)[0]
    check(f'random finite Lambda {t}', a==-rate(m,4,2)/(Q[2][2]-Q[4][4]), str(float(a)))
for t in range(5):
    pts=[]
    for _ in range(2):
        x=[F(rng.randint(1,30),100) for _ in range(3)]; pts.append((F(rng.randint(1,20),10),tuple(x)))
    Q,l42,l422=xi_Q(pts,4); a,_=first_col_via_U(Q,4)
    check(f'random finite Xi {t} (simultaneous mergers)', l422>0 and a[2]==F(1,2) and a[3]==-(l42+l422)/(Q[2][2]-Q[4][4]) and a[3]<0, str(float(a[3])))
    check('   Lemma 4.7', all(-Q[k+1][k+1]+Q[k][k]==F(2,k+1)*Q[k+1][k] for k in (2,3)))

# ---------- 3. closed forms for a5, a6 ----------
print('\n[3] a5, a6 in h_j = int (1-x)^j Lambda  (symbolic identity)')
import sympy as sp
h=[sp.Integer(1)]+list(sp.symbols('h1:5'))
ms=[sp.expand(sum((-1)**i*comb(j,i)*h[i] for i in range(j+1))) for j in range(5)]
def a_sym(i):
    Q=[[sp.expand(x) for x in r] for r in Qmat(ms,i)]
    return left_row(Q,i,sp.cancel)[0]
_,h1,h2,h3,h4=h
f5=(2*h3-h2)/(2*(3*h2+4*h3))
n6=2*h2*h3+4*h3**2-5*h2*h4+h3*h4-5*h4**2
f6=n6/((4*h3+5*h4)*(2*h1+3*h2+4*h3+5*h4))
check('a5 formula', sp.cancel(a_sym(5)-f5)==0, f5)
check('a6 formula', sp.cancel(a_sym(6)-f6)==0, f6)
r=sp.symbols('r')
check('on h3=h2/2, h4=r h2: numerator = -(10r^2+9r-4)/2 * h2^2', sp.expand(n6.subs({h4:r*h2}).subs({h3:h2/2})+sp.Rational(1,2)*h2**2*(10*r**2+9*r-4))==0)
r0=(R-9)/20
check('r0=(sqrt241-9)/20 is the root', 10*r0*r0+9*r0-4==0, float(r0)); check('1/4 < r0 < 1/2', pos(r0-F(1,4)) and pos(F(1,2)-r0))

# ---------- 4. two-atom symmetric counterexample ----------
def sym_rate(comp, n, k):
    """int z^k (1-z)^(n-k) mu(dz), mu = sum c*(delta_{1/2+s}+delta_{1/2-s}), comp = [(c, s^2)]; odd powers of s cancel"""
    tot=K(0)
    for c,t in comp:
        for j in range(0,n+1,2):
            co=sum(comb(k,i)*comb(n-k,j-i)*(-1)**(j-i) for i in range(j+1) if i<=k and j-i<=n-k)
            if co: tot=tot+c*2*co*F(1,2)**(n-j)*t**(j//2)
    return tot
def sym_Q(comp,n):
    Q=[[K(0)]*(n+1) for _ in range(n+1)]
    for i in range(2,n+1):
        for j in range(1,i): Q[i][j]=comb(i,i-j+1)*sym_rate(comp,i,i-j+1)
        s=K(0)
        for j in range(1,i): s=s+Q[i][j]
        Q[i][i]=-s
    return Q
def zeros(a): return [i+1 for i,x in enumerate(a) if x==0]
print('\n[4] Lambda* = x^2 (delta_{1/2+s}+delta_{1/2-s}), s^2=(sqrt241-14)/20')
v=(R-14)/20; check('0 < s^2 < 1/4', pos(v) and pos(F(1,4)-v), f's^2={float(v):.12f} atoms {0.5-float(v)**.5:.10f}, {0.5+float(v)**.5:.10f}')
N=12; Q=sym_Q([(F(1),v)],N); a,U=first_col_via_U(Q,N)
check('all Q_{k,k-1}>0, k<=12', all(pos(Q[k][k-1]) for k in range(2,N+1)))
check('lambda strictly increasing', all(pos(Q[k][k]-Q[k+1][k+1]) for k in range(1,N)))
for i,x in enumerate(a): print(f'   a{i+1} = {x}  ~ {float(x):.12g}')
check('eigenvector route agrees', all(left_row(Q,i)[0]==a[i-1] for i in range(2,N+1)))
check('U a = e1 re-multiplied', all(sum((U[i][j]*a[j-1] for j in range(1,i+1)),K(0))==(1 if i==1 else 0) for i in range(1,N+1)))
check('zeros exactly at 5,6,7,9,11 up to 12', zeros(a)==[5,6,7,9,11])
for n in range(3,N+1):
    psi=len([z for z in zeros(a) if z<=n]); b=(n-1)//2-1
    print(f'   n={n}: psi={psi}, conjectured bound={b}, {"VIOLATED" if psi>b else "ok"}')
check('violated for each 6<=n<=12', all(len([z for z in zeros(a) if z<=n])>(n-1)//2-1 for n in range(6,N+1)))

# ---------- 5. scout's atoms 1/10,1/5,7/10 ----------
print("\n[5] scout's atoms, Lambda weights (w1,w2,1), exact in Q(sqrt241)")
ys=[F(9,10),F(4,5),F(3,10)]
# nu_i = y_i^2 w_i ; sum nu (y-1/2)=0, sum nu (y^2-r0)=0
c=[[y**2*(y-F(1,2)) for y in ys],[y**2*(y**2-r0) for y in ys]]
det=c[0][0]*c[1][1]-c[0][1]*c[1][0]
w1=(-c[0][2]*c[1][1]+c[0][1]*c[1][2])/det; w2=(-c[0][0]*c[1][2]+c[0][2]*c[1][0])/det
check('weights positive', pos(w1) and pos(w2), f'{w1} ~{float(w1):.8f}; {w2} ~{float(w2):.8f}')
m=[w1*F(1,10)**j+w2*F(1,5)**j+F(7,10)**j for j in range(8)]
Q3=Qmat(m,8); a3,_=first_col_via_U(Q3,8); print('   a =',[f'{float(x):.6g}' for x in a3])
check('all Q_{k,k-1}>0', all(pos(Q3[k][k-1]) for k in range(2,9)))
check('zeros exactly {5,6} up to 8 (not symmetric: a7 != 0)', zeros(a3)==[5,6])

# ---------- 6. odd-zero theorem on other symmetric measures; control ----------
print('\n[6] symmetric mu: odd zeros; asymmetric control')
for t in range(4):
    comp=[(F(rng.randint(1,20),7),F(rng.randint(0,24),100)) for _ in range(3)]
    Qs=sym_Q(comp,11); b,_=first_col_via_U(Qs,11)
    check(f'random symmetric mu {t}: zeros exactly 5,7,9,11', zeros(b)==[5,7,9,11])
    check('   N-eigenvalue: lam3 = |mu|/2', -Qs[3][3]==sum(c for c,_ in comp))
b,_=first_col_via_U(Qmat(moments([F(1,3),F(3,5)],[F(1),F(2)],11),11),11)
check('asymmetric two-atom control: no zeros up to 11', zeros(b)==[], [f'{float(x):.3g}' for x in b])

# ---------- 7. a8 by intermediate value theorem ----------
print('\n[7] mu_t = (p/t-weighted): atoms 1/2, 1/2+-sqrt t with E_nu sigma^2 = v; sign change of a8')
def comp_t(t):
    # nu prob: mass p=v/t on +-sqrt t (half each), 1-p at 1/2; mu = nu/(y^2 z^2), y z = 1/4 - sigma^2
    p=v/t; return [(p*F(1,2)/(F(1,4)-t)**2, K(t)), ((1-p)*F(1,2)*16, K(0))]
sg=[]
for t in (F(14,100),F(15,100)):
    comp=comp_t(t); check(f't={t}: weights positive', all(pos(c) for c,_ in comp))
    Qt=sym_Q(comp,9); b,_=first_col_via_U(Qt,9); sg.append(b[7].sign())
    print(f'   t={t}: a8 = {b[7]} ~ {float(b[7]):.6g}; zeros {zeros(b)}')
    check('   zeros exactly 5,6,7,9 up to 9',zeros(b)==[5,6,7,9])
check('a8 changes sign on t in [14/100,15/100]', sg[0]*sg[1]<0, sg)
print('\nALL PASS' if ok_all else '\nSOMETHING FAILED'); sys.exit(0 if ok_all else 1)
