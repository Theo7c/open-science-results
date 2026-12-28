"""Exact EPPF p_n of the Lambda-coalescent allelic partition (recursion eq. (recursion) of 2611.30994v2), Fractions."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
class Exact:
    def __init__(s, theta, atoms=None, beta=None):
        """atoms: list of (x,w); beta: integer/rational (a,b): Lambda = Beta(a,b) probability law."""
        s.r=F(theta)/2; s.atoms=[(F(x),F(w)) for x,w in (atoms or [])]; s.beta=beta
        s.lam=lru_cache(None)(s._lam); s.rho=lru_cache(None)(s._rho); s.P=lru_cache(None)(s._P)
    def _lam(s,b,m):
        t=sum((w*x**(m-2)*(1-x)**(b-m) for x,w in s.atoms),F(0))
        if s.beta:
            a,c=map(F,s.beta); u=F(1)
            for i in range(m-2): u*=a+i
            for i in range(b-m): u*=c+i
            for i in range(b-2): u/=a+c+i
            t+=u
        return t
    def _rho(s,n): return sum(comb(n,m)*s.lam(n,m) for m in range(2,n+1))+n*s.r
    def p(s,*c): return s.P(tuple(sorted(c,reverse=True)))
    def _P(s,c):
        n=sum(c)
        if n==1: return F(1)
        t=F(0)
        for j,v in enumerate(c):
            if v==1: t+=s.r*s.p(*(c[:j]+c[j+1:]))
            for m in range(2,v+1): t+=s.lam(n,m)*comb(v,m)*s.p(*(c[:j]+(v-m+1,)+c[j+1:]))
        return t/s.rho(n)
    def ratio(s,b,c):
        """p(b+1,1,c)/(b p(b,2,c)); the claim is >= 1."""
        d=b*s.p(b,2,*c); return None if d==0 else s.p(b+1,1,*c)/d
