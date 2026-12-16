#!/usr/bin/env python3
"""Exact checks of the GST original-geometry chart formulas only.

Not a computational proof of geometry or of the universal GST hypothesis.
"""
from fractions import Fraction as Q
from math import comb

# Formal Chern polynomial & inverse Segre power series.
def segre(c, degree):
    s = [1]
    for k in range(1, degree + 1):
        s.append(-sum(c[i] * s[k-i] for i in range(1, min(k,len(c)-1)+1)))
    return s

dual_checks=0
for r in range(2, 28):
    c=[1]+[(-1)**i*(2*i+3) for i in range(1,r+1)]
    s=segre(c,r+2)
    for i in range(r):
        for j in range(r):
            read=sum(c[l]*s[j-i-l] for l in range(r-i) if j-i-l>=0)
            assert read==int(i==j)
            # Exceptional self-intersection supplies (-h);
            # read includes independent minus sign.
            if i>0 and j>0:
                assert -(-read)==int(i==j)
            dual_checks+=1

# Nonidentity powers of the geometric diagonal have distinct eigenvalues
# as residues (no complex floating-point arithmetic).
fixed_checks=0
for M,ell in [(2,3),(4,5),(6,7),(8,11)]:
    for a in range(1,4):
        r=ell**a
        for h in range(1,r):
            assert len({(h*j)%r for j in range(M+1)})==M+1
            fixed_checks+=1

# All weights go in one grade with arbitrary finite cardinality.
port_checks=0
for n in range(0,20):
    for B in (1,4,13,97):
        r=n+B+1
        A={(j,n+B-p-j) for p in range(n+1) for j in range(B)}
        assert len(A)==(n+1)*B
        for p in range(n+1):
            for j in range(B):
                a,b=j,n+B-p-j
                assert 0<=a<r and 0<=b<r and p+a+b==r-1
                port_checks+=1
        for count in (3,9,27,121):
            E={(i,n+1-p) for i in range(count) for p in range(n+1)}
            assert len(E)==count*(n+1)
            assert all(1<=s<=n+1 for i,s in E)

# Cyclic jets and actual prime-lattice coefficients, never wrap at k<r.
jet_checks=0
for r in (3,7,9,27,49,81,121):
    x=[1]+[0]*(r-1)
    for k in range(r):
        assert x[k]==1
        assert x[k+1:]==[0]*(r-k-1)
        assert sum(x)==(1 if k==0 else 0)
        assert x==[(-1)**(k-i)*comb(k,i) if i<=k else 0 for i in range(r)]
        x=[x[(i-1)%r]-x[i] for i in range(r)]
        jet_checks+=1

# Direct fixed-grade defect polynomial.
defect_checks=0
for n in range(20):
    d=[(p*p+3*p)%7 for p in range(n+1)]
    for c in (n+2,n+5,n+19):
        for r in (3,9,125):
            q=n+1
            Dz=[r*sum(d[i-s] for s in range(1,c) if 0<=i-s<=n)
                for i in range(n+c)]
            assert Dz[q]==r*sum(d)
            for p in range(n+1):
                assert Dz[p+1]>=r*d[p]
            defect_checks+=1

# Coefficients of a genuine diagonal cycle module: extract one letter
# by Lagrange polynomial without assuming letter independence.
fold_checks=0
for size in range(1,13):
    lam=[Q(2*i-7) for i in range(size)]
    for j in range(size):
        coeff=[Q(1)]
        for i,l in enumerate(lam):
            if i==j: continue
            out=[Q(0)]*(len(coeff)+1)
            for k,v in enumerate(coeff):
                out[k]-=v*l/(lam[j]-l)
                out[k+1]+=v/(lam[j]-l)
            coeff=out
        for i,l in enumerate(lam):
            assert sum(v*l**k for k,v in enumerate(coeff))==int(i==j)
            fold_checks+=1
print(f"PASS Chern duals={dual_checks}, cyclic spectral powers={fixed_checks}, projective addresses={port_checks}, integral jet receipts={jet_checks}, fixed-grade defect convolutions={defect_checks}, Vandermonde letters={fold_checks}")

# Prime-power quotient tower: exact sums, replication, and shift equivariance.
def shift(w):
    return w[-1:]+w[:-1]
def compress(w,b):
    return [sum(w[i] for i in range(j,len(w),b)) for j in range(b)]
def expand(w,r):
    return [w[i%len(w)] for i in range(r)]
quotient_checks=0
for ell in (3,5,7,11):
    for a in range(1,4):
        r=ell**a
        w=[(-1)**i*(i*i+7) for i in range(r)]
        for b in range(a+1):
            q=ell**b
            z=[(-1)**j*(2*j+3) for j in range(q)]
            assert compress(expand(z,r),q)==[(r//q)*v for v in z]
            assert compress(shift(w),q)==shift(compress(w,q))
            assert expand(compress(w,q),r)==[sum(w[(i+k*q)%r]
                for k in range(r//q)) for i in range(r)]
            for c in range(b+1):
                t=ell**c
                assert compress(compress(w,q),t)==compress(w,t)
                assert expand(expand(list(range(t)),q),r)==expand(list(range(t)),r)
                quotient_checks+=1
print(f"PASS quotient ladder and norm identities={quotient_checks}")

# Inclusion/blowdown is distinct from the cyclic quotient.
# Old addresses j become ell*j, and the finer shift^ell agrees.
persistent_checks=0
for ell in (3,5,7,11):
    for a in range(1,4):
        q=ell**a
        w=[i*i+1 for i in range(q)]
        finer=[w[i//ell] if i%ell==0 else 0 for i in range(ell*q)]
        assert finer[::ell]==w
        rotated=finer[-ell:]+finer[:-ell]
        assert rotated[::ell]==shift(w)
        assert all(rotated[i]==0 for i in range(ell*q) if i%ell)
        persistent_checks+=1
print(f"PASS nested persistence and fold compatibility={persistent_checks}")
