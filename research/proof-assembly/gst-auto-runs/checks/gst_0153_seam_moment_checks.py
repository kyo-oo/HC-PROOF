#!/usr/bin/env python3
"""Exact finite arithmetic audits for the native affine seam-moment proof.
Not evidence of arbitrary-X support existence or analytic Stokes comparison.
"""
from itertools import permutations
from math import comb, factorial
from random import Random

def p_sign(q):
    return (-1)**sum(q[i]>q[j] for i in range(len(q)) for j in range(i+1,len(q)))

# Gaussian integers stored as (a,b); exact, no floats.
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def mul(x,y):return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def scale(a,x):return (a*x[0],a*x[1])

def det(columns):
    n=len(columns);out=(0,0)
    for p in permutations(range(n)):
        term=(p_sign(p),0)
        for i in range(n):term=mul(term,columns[p[i]][i])
        out=add(out,term)
    return out

def check_boundary_moment(v):
    n=len(v)-1
    lhs=(0,0)
    for i in range(n+1):
        lhs=add(lhs,scale((-1)**i,det([col for j,col in enumerate(v) if j!=i])))
    rhs=det([[sub(v[j][i],v[0][i]) for i in range(n)] for j in range(1,n+1)])
    assert lhs==rhs,(v,lhs,rhs)

def check_rank_defect(n):
    # all vertices in a complex coordinate hyperplane.
    v=[[(j+i,2*j-i) if i<n-1 else (0,0) for i in range(n)] for j in range(n+1)]
    check_boundary_moment(v)
    assert det([[sub(v[j][i],v[0][i]) for i in range(n)] for j in range(1,n+1)])==(0,0)

def check_wave(m):
    for r in range(m+1):
        q=sum((-1)**(m-j)*comb(m,j)*j**r for j in range(m+1))
        assert q==(0 if r<m else factorial(m)),(m,r,q)

if __name__=='__main__':
    rng=Random(153)
    for n in range(1,7):
        for i in range(30):
            v=[[(rng.randrange(-3,4),rng.randrange(-3,4)) for k in range(n)] for j in range(n+1)]
            check_boundary_moment(v)
        check_rank_defect(n)
    for m in range(1,41):check_wave(m)
    print("180 exact Gaussian-integer affine determinant boundary identities PASS.")
    print("Six rank-defect affine moment checks PASS.")
    print("860 exact cardinal-wave polynomial difference moments PASS (orders 1..40).")
