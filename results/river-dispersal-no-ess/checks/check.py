# Exact identity checks and interval evaluation of the constants in PROOF.md. No ODE is solved.
import sympy as sp
from mpmath import iv, mpf
x,t,D=sp.symbols('x t D',positive=True)
def I(f,a,b,v=x): return sp.integrate(sp.expand(f),(v,a,b))
# Identities (3),(6) are linear in g:=theta'-delta*theta'', so any theta meeting the two end conditions tests them.
for dl,l,c2,c3 in ((2,3,1,-2),(sp.Rational(3,2),4,-1,5)):
    a=sp.symbols('a'); th=a*(1+x/dl)+c2*x**2+c3*x**3
    th=th.subs(a,sp.solve(th.subs(x,l),a)[0]); d1=sp.diff(th,x); g=d1-dl*sp.diff(th,x,2); J=th-dl*d1
    E=sp.exp(-x/dl); G=I(E*d1*J,0,l)
    K=I(J,0,t,x); P0=-d1.subs(x,l)
    r6=I(sp.exp(-t/dl)*g.subs(x,t)*K,0,l,t)/dl-sp.exp(-sp.Integer(l)/dl)*P0*K.subs(t,l)
    mass=I(E*g,0,l)-(th.subs(x,0)+dl*P0*sp.exp(-sp.Integer(l)/dl))
    ph=E**sp.Rational(1,2)*th; dph=sp.diff(ph,x)
    # (1-theta)phi^2 is replaced by -theta*(delta theta''-theta')e^{-x/delta}, which (1) makes equal
    V=I(sp.expand(E*th*g),0,l)
    f0=th.subs(x,0)**2/2
    r3=I(E*th**2,0,l)/(2*dl)+f0-V
    N0=-dl*I(sp.expand(dph**2),0,l)-I(E*th**2,0,l)/(4*dl)+V-f0
    dN=I(E*th**2,0,l)/(4*dl**2)-I(sp.expand(dph**2),0,l)
    print('delta',dl,'l',l,'| (6):',sp.simplify(G-r6),' mass:',sp.simplify(mass),' (3):',sp.simplify(G-r3),' N_delta:',sp.simplify(N0),' dN-G/delta:',sp.simplify(dN-G/dl))
    if any(sp.simplify(e) != 0 for e in (G-r6,mass,G-r3,N0,dN-G/dl)):
        raise SystemExit("identity check failed")
iv.dps=30
q=lambda a,b=1: iv.mpf(a)/b
def A(d): c=iv.sqrt((4*d-1)/2); return (1-1/(4*d))/2*c/iv.sqrt(1+c*c)*iv.exp(-iv.pi/c)
def R(d,l): return l*iv.exp(-l/d)*(4*(1+iv.sqrt(1+d/3))+2*d/3)
P=(1+iv.sqrt(q(11)))/30; Dm=q(21,20); w=q(131,20)
margin=1-1/(4*Dm)-P*w/2-Dm*iv.pi**2/w**2
print('case B margin at delta=30:',margin)
l0=2*iv.sqrt(q(2))*iv.pi*30/iv.sqrt(q(119))
print('l0 bound at delta=30:',l0)
if not (margin > q(49,1000) and l0 < q(49,2)):
    raise SystemExit('margin or length bound failed')
for lo,hi in ((q(1,2),q(5)),(q(5),q(20)),(q(20),q(30))):
    u,v=A(lo)**3,R(hi,q(400)); print('A^3',u,'R',v,'OK' if u.a>v.b else 'FAIL')
    if not u.a>v.b: raise SystemExit('endpoint comparison failed')
