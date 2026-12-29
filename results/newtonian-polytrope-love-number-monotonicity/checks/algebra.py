from sympy import *
U,q,n,s,c,z=symbols('U q n s c z',positive=True)
dU=U*(3-U-n*q); dq=q*(U-1+q)
print('E\':',simplify((dU+3*dq).subs(U,3-3*q)-3*q*(1-q)*(5-n))==0)
print('F\':',simplify((dU+n*dq).subs(U,3-n*q)-n*q*(2-(n-1)*q))==0)
Q=Rational(5,3)*s+c*s**2
r=series(diff(Q,s)-Q*(2-s+Q/n)/((3-s)*(Q-s)),s,0,2).removeO()
print('c:',simplify(solve(r.coeff(s,1),c)[0]-Rational(5,63)*(5/n-1))==0,'order0:',simplify(r.coeff(s,0)))
th=1-z**2/6+n*z**4/120
print('centre U,q:',series(z*th**n/-diff(th,z),z,0,4),series(-z*diff(th,z)/th,z,0,4))
l,e,V=symbols('l eta V'); y=e-(l-2)
print('y eq:',expand(l*(l+1)-e*(e-1)-2*V*(e+1)-(-(e+l-3+2*V)*y+2*(3-V)*(l-1))))
