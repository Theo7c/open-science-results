# Simulation check of exact.py with squares of width 1e-4 (inside every stated limit). Uses est() from negative.py.
import numpy as np
from math import sqrt
s=open('negative.py').read(); exec(s[:s.index('N,k=int')])
for n,N,k,c,e in [("(3,1) I2",3,1,[(590,-163),(314,916),(894,591),(1628,776),(664,1764)],(.096,-.016)),
 ("(4,2) I1",4,2,[(596,364),(420,73),(399,870),(225,462),(108,113)],(-.0176,.0008)),
 ("(4,2) I2",4,2,[(642,708),(185,610),(876,546),(456,397),(629,495)],(.0072,-.016)),
 ("negative.py (4,2) I2",4,2,[(634,718),(181,604),(869,555),(444,402),(641,507)],(0,-.0292))]:
    r=np.random.default_rng(42); c=np.array(c)/1000; P=[est(*draw(c,N,50000,r,1e-4),k) for _ in range(8)]
    for m in (0,1):
        V=np.concatenate([p[m] for p in P]); se=V.std()/sqrt(len(V)); print(f"{n}: I{m+1} simulated {V.mean():+.5f} se {se:.5f} exact {e[m]:+.5f} difference {(V.mean()-e[m])/se:+.1f} se")
