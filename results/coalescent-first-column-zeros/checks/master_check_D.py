"""Independent exact check of claim (D), written by the lab master without reading lib.py/verify.py.
Field Q(sqrt241, sqrt d), elements a + b*r + c*q + e*r*q (r=sqrt241, q=sqrt d), Fraction coefficients.
Lambda-coalescent rates: lambda_{k,l} = int x^{l-2}(1-x)^{k-l} Lambda(dx); Q_{k,k-l+1} = C(k,l) lambda_{k,l}.
a_i = v_1 where v is the left eigenvector of Q for -lambda_i with v_i = 1 (recursion (1) of PROOF.md)."""
from fractions import Fraction as F
from math import comb
from decimal import Decimal, getcontext
getcontext().prec = 80
class K:
    D = None
    def __init__(s, a=0, b=0, c=0, e=0): s.v = tuple(F(x) for x in (a, b, c, e))
    def __add__(s, o): o = k(o); return K(*[x + y for x, y in zip(s.v, o.v)])
    __radd__ = __add__
    def __neg__(s): return K(*[-x for x in s.v])
    def __sub__(s, o): return s + (-k(o))
    def __rsub__(s, o): return k(o) - s
    def __mul__(s, o):
        o = k(o); a, b, c, e = s.v; A, B, C, E = o.v; R, D = 241, K.D
        return K(a*A + R*b*B + D*c*C + R*D*e*E, a*B + b*A + D*(c*E + e*C),
                 a*C + c*A + R*(b*E + e*B), a*E + e*A + b*C + c*B)
    __rmul__ = __mul__
    def conj(s, sr, sq): a, b, c, e = s.v; return K(a, sr*b, sq*c, sr*sq*e)
    def inv(s):
        p = s.conj(-1, 1) * s.conj(1, -1) * s.conj(-1, -1); n = (s * p).v
        assert n[1] == n[2] == n[3] == 0 and n[0] != 0; return p * (1 / n[0])
    def __truediv__(s, o): return s * k(o).inv()
    def __rtruediv__(s, o): return k(o) * s.inv()
    def __pow__(s, n):
        r = K(1)
        for _ in range(n): r = r * s
        return r
    def iszero(s): return all(x == 0 for x in s.v)
    def dec(s):
        a, b, c, e = (Decimal(x.numerator) / Decimal(x.denominator) for x in s.v)
        r, q = Decimal(241).sqrt(), Decimal(K.D).sqrt(); return a + b*r + c*q + e*r*q
def k(x): return x if isinstance(x, K) else K(x)
def first_column(atoms, nmax):
    """atoms: list of (x, w) with Lambda = sum w delta_x."""
    lam = lambda kk, l: sum((w * x**(l - 2) * (1 - x)**(kk - l) for x, w in atoms), K())
    Q = {}; L = {1: K()}
    for kk in range(2, nmax + 1):
        L[kk] = K()
        for l in range(2, kk + 1):
            Q[(kk, kk - l + 1)] = comb(kk, l) * lam(kk, l); L[kk] = L[kk] + Q[(kk, kk - l + 1)]
    out = {}
    for i in range(1, nmax + 1):
        v = {i: K(1)}
        for j in range(i - 1, 0, -1):
            v[j] = -sum((v[m] * Q[(m, j)] for m in range(j + 1, i + 1)), K()) / (L[i] - L[j])
        out[i] = v[1]
    return out
K.D = 2
kin = first_column([(K(0), K(1))], 4); d12 = first_column([(K(F(1, 2)), K(1))], 4)
print("baseline Kingman a4 =", kin[4].v[0], "(expect -1/5);  delta_1/2 a4 =", d12[4].v[0], "(expect -1/7)")
assert kin[4].v == (F(-1, 5), 0, 0, 0) and d12[4].v == (F(-1, 7), 0, 0, 0)
V = K(F(-14, 20), F(1, 20))  # (sqrt241 - 14)/20
for t, d in ((F(14, 100), 14), (F(15, 100), 15)):
    K.D = d; s = K(0, 0, F(1, 10))  # sqrt t = sqrt(d)/10
    assert (s * s).v == (t, 0, 0, 0)
    # nu_t: mass V/(2t) at y = 1/2 +- sqrt t, mass 1 - V/t at y = 1/2; Lambda = nu/(1-x)^2, x = 1 - y
    pts = [(K(F(1, 2)) - s, V / (2 * t)), (K(F(1, 2)) + s, V / (2 * t)), (K(F(1, 2)), 1 - V / t)]
    atoms = [(1 - y, m / (y * y)) for y, m in pts]
    for x, w in atoms: assert 0 < x.dec() < 1 and w.dec() > 0
    a = first_column(atoms, 9)
    print(f"t = {t}: exact zero a5,a6,a7,a9:", [a[i].iszero() for i in (5, 6, 7, 9)],
          " a8 ~", format(a[8].dec(), '.6e'), " exact coeffs (1, r, q, rq):", [str(x) for x in a[8].v])
    # exact sign: a8 = p + q*sqrt241 with rational p, q (checked); sign decided by comparing squares
    p, q, c, e = a[8].v; assert c == 0 and e == 0
    sp, sq = (p > 0) - (p < 0), (q > 0) - (q < 0)
    sign = sp if sq in (0, sp) else (sq if q*q*241 > p*p else sp)
    print(f"   exact sign of a8 at t = {t}: {'+' if sign > 0 else '-'}")
