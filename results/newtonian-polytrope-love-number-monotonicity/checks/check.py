"""SC-07 kill test. Code A: Lane-Emden + Radau in xi. Code B: phase plane, U as independent variable."""
import numpy as np
from scipy.integrate import solve_ivp
X = np.concatenate([np.linspace(.02,.98,97),[.99,.995]])
tol = dict(rtol=1e-11, atol=1e-13)

def A(n):
    e=1e-2; c4=n/120; c6=-n*(8*n-5)/15120
    th=1-e**2/6+c4*e**4+c6*e**6; dth=-e/3+4*c4*e**3+6*c6*e**5
    f=lambda z,y:[y[1],-2*y[1]/z-max(y[0],0)**n]
    ev=lambda z,y:y[0]
    ev.terminal=True; ev.direction=-1
    s=solve_ivp(f,(e,1e5),[th,dth],method='DOP853',events=ev,dense_output=True,**tol)
    z1=s.t_events[0][0]
    def U(x):
        y=s.sol(x*z1); return x*z1*np.maximum(y[0],0)**n/-y[1]
    # eta ~ n z^2 * 2/35 near the centre (from U = 3 - n z^2/5)
    r=solve_ivp(lambda x,h:(6-h*(h-1)-2*U(x)*(h+1))/x,(e/z1,1),[2*n*e*e/35],method='LSODA',**tol)
    h=r.y[0,-1]
    # below the first integration point use the series
    xs=X*z1; u=np.where(xs>=e,U(np.maximum(X,e/z1)),3-n*xs**2/5)
    return u,(3-h)/(2*(2+h)),z1

def B(n):
    # s = 3-U; Q = 5s/3 + (5/63)(5/n-1)s^2; t = ln x. Variable a = -ln U + ln(3-U) covers (0,3).
    s0=min(1e-4,1e-4*n); c=5/63*(5/n-1); Q0=5*s0/3+c*s0**2
    a0=np.log(s0/(3-s0))
    # w = ln Q ; dU/da = -U(3-U)/3
    def f(a,y):
        U=3/(1+np.exp(a)); S=3-U; Q=np.exp(y[0]); D=Q-S
        g=S/(3*D)              # dt/da
        return [(U-1+Q/n)*g, g, (6-y[2]*(y[2]-1)-2*U*(y[2]+1))*g]
    a1=40*max(n,1)+20
    # eta at s0: eta = 2 s/7
    ev=lambda a,y:y[0]-np.log(n*1e9)      # stop at q = 1e9, where 1-x = 1e-9
    ev.terminal=True
    r=solve_ivp(f,(a0,a1),[np.log(Q0),0,2*s0/7],method='LSODA',events=ev,dense_output=True,rtol=1e-10,atol=1e-12)
    assert r.status==1
    aa=np.linspace(a0,r.t[-1],20001); t=r.sol(aa)[1]
    t=t-r.y[1,-1]-1e-9; h=r.y[2,-1]
    return aa,t,(3-h)/(2*(2+h)),r

if __name__=='__main__':
    ns=np.unique(np.round(np.concatenate([[.001,.002,.005],np.arange(.01,.1,.01),np.arange(.1,4.8,.05),np.arange(4.8,4.96,.01)]),6))
    PU=None; worstU=-9; worstK=-9; dk=0; du=0; K=[]
    for n in ns:
        u,k,z=A(n); a,t,kb,r=B(n)
        ub=3/(1+np.exp(np.interp(np.log(X),t,a)))
        dk=max(dk,abs(k-kb))
        good=X>np.exp(t[0]); du=max(du,np.max(np.abs(u-ub)[good],initial=0))
        if PU is not None:
            worstU=max(worstU,np.max((u-PU)/(n-pn))); worstK=max(worstK,(k-K[-1])/(n-pn),(kb-pkb)/(n-pn))
        PU=u; pn=n; pkb=kb; K.append(k)
    print('n grid',len(ns),ns[0],ns[-1])
    print('max slope dU/dn over grid (must be <0):',worstU)
    print('max slope dk2/dn, both codes (must be <0):',worstK)
    print('max |k2 A-B|',dk,' max |U A-B| (B linearly interpolated)',du)
    print('k2(1)=',A(1.)[1],' exact 15/(2pi^2)-1/2 =',15/(2*np.pi**2)-.5)
    for n in (.001,.5,1.5,2,3,4,4.5,4.9): print(n,A(n)[1],B(n)[2])
