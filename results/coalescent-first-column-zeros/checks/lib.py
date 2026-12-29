"""Exact block-counting rates and first column of U^-1 (arXiv:1510.05631v2, Lemma 2.5).
Works with Fraction or sympy numbers. Lambda enters only through moments m[j]=int x^j Lambda(dx)."""
from fractions import Fraction as F
from math import comb

def rate(m, n, k):
    """lambda_{n,k} = int x^(k-2)(1-x)^(n-k) Lambda(dx)"""
    return sum((-1)**j*comb(n-k, j)*m[k-2+j] for j in range(n-k+1))

def Qmat(m, n):
    """Q[i][j], 1-based, i blocks -> j blocks (k=i-j+1 of them merge); diagonal = -lambda_i"""
    Q = [[0]*(n+1) for _ in range(n+1)]
    for i in range(2, n+1):
        for j in range(1, i):
            Q[i][j] = comb(i, i-j+1)*rate(m, i, i-j+1)
        Q[i][i] = -sum(Q[i][1:i])
    return Q

def first_col_via_U(Q, n, simp=lambda x: x):
    """literal recursion of Lemma 2.5, then U a = e_1"""
    lam = [None]+[-Q[i][i] for i in range(1, n+1)]
    U = [[0]*(n+1) for _ in range(n+1)]
    for j in range(1, n+1):
        U[j][j] = F(1)
        for i in range(j+1, n+1):
            U[i][j] = simp(sum(Q[i][k]*U[k][j] for k in range(j, i))/(lam[i]-lam[j]))
    a = [None, F(1)]
    for i in range(2, n+1):
        a.append(simp(-sum(U[i][j]*a[j] for j in range(1, i))))
    return a[1:], U

def left_row(Q, i, simp=lambda x: x):
    """row i of U^-1: left eigenvector v Q = -lambda_i v, v_i=1"""
    lam = lambda k: -Q[k][k]
    v = [None]*(i+1); v[i] = F(1)
    for j in range(i-1, 0, -1):
        v[j] = simp(-sum(v[k]*Q[k][j] for k in range(j+1, i+1))/(lam(i)-lam(j)))
    return v[1:]

def moments(atoms, weights, d):
    return [sum(w*z**j for z, w in zip(atoms, weights)) for j in range(d+1)]
