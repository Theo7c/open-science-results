"""Spin 1/2, Pauli matrices: sign of the word X+ Z+ X- Z- for both orders of the x-difference."""
import numpy as np
X=np.array([[0,1],[1,0]]);Z=np.diag([1,-1]);I=np.eye(2,dtype=int);K=np.kron
p=lambda A:K(A,I)+K(I,A);m=lambda A:K(A,I)-K(I,A)
print('spin 1/2 literal: Tr X+Z+X-Z- =',np.trace(p(X)@p(Z)@m(X)@m(Z)))
print('Pearce-Monroe order (x-difference = -X-): Tr X+Z+(-X-)Z- =',np.trace(p(X)@p(Z)@(-m(X))@m(Z)))
