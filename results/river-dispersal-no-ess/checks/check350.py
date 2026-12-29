"""Run with Python and python-flint. All comparisons use disjoint Arb balls."""
from flint import arb, ctx

ctx.prec = 128
pi = arb.pi()
D, w = arb(51)/50, arb(319)/50
P = (1 + arb(10).sqrt())/27
margin = 1 - 1/(4*D) - P*w/2 - D*pi**2/w**2
print("sine margin", margin)
if not margin > arb(15)/1000:
    raise SystemExit("insufficient sine margin")

for left, right in [(arb(1)/2, 5), (5, 20), (20, 24), (24, 27)]:
    a, b = arb(left), arb(right)
    c = ((4*a-1)/2).sqrt()
    A = (1-1/(4*a))/2 * c/(1+c*c).sqrt() * (-pi/c).exp()
    R = 350*(-350/b).exp()*(4*(1+(1+b/3).sqrt())+2*b/3)
    print(left, right, A**3, R)
    if not A**3 > R:
        raise SystemExit("interval comparison failed")
