#!/usr/bin/env python3
"""Exact source-coefficient audits, not tests of arbitrary-X geometry."""
from fractions import Fraction
from itertools import product
from math import gcd
from random import Random

def rank(cols, rows):
    # Column elimination, over exact rational numbers.
    pivots = {}
    for col in cols:
        w = list(map(Fraction, col))
        assert len(w) == rows
        for i in range(rows):
            v=w[i]
            if not v:
                continue
            if i in pivots:
                p = pivots[i]
                w = [x-v*y for x,y in zip(w,p)]
            else:
                pivots[i] = [x/v for x in w]
                break
    return len(pivots)

def eye(d):
    return [[int(i==j) for i in range(d)] for j in range(d)]

def path(deposits, d):
    m = len(deposits)+1
    cols=[]
    for i, basis in enumerate(deposits):
        for a in basis:
            w=[0]*(m*d)
            w[i*d:(i+1)*d]=a
            w[(i+1)*d:(i+2)*d]=[-x for x in a]
            cols.append(w)
    return cols

def coords(w,d,n):
    blocks=[w[i*d:(i+1)*d] for i in range(n+1)]
    return [sum(b[j] for b in blocks) for j in range(d)],[
        [sum(b[j] for b in blocks[:i+1]) for j in range(d)]
        for i in range(n)
    ]

def assemble(c, labels,d):
    n=len(labels)
    w=[0]*((n+1)*d)
    w[n*d:]=c
    for i,a in enumerate(labels):
        for j,x in enumerate(a):
            w[i*d+j]+=x
            w[(i+1)*d+j]-=x
    return w

def partition_suite():
    tests=0
    for n in range(7):
        for d in range(5):
            basis=eye(d)
            for l in range(d+1):
                for bits in product((0,1),repeat=n):
                    edge_bases=[basis[:l] if x else basis for x in bits]
                    cols=path(edge_bases,d)
                    r=rank(cols,(n+1)*d)
                    assert r==sum(map(len,edge_bases))
                    assert (n+1)*d-r==d+sum(bits)*(d-l)
                    # Merge one open boundary and check exact jump.
                    if any(bits):
                        coarse=list(bits); coarse[coarse.index(1)]=0
                        cc=path([basis[:l] if x else basis for x in coarse],d)
                        rc=rank(cc,(n+1)*d)
                        assert rc-r==d-l
                        assert rank(cols+cc,(n+1)*d)==rc
                    tests+=1
    print("Exact Q all grouping masks, n=0..6, d=0..4:",tests)
    return tests

def heterogeneous_suite():
    rng=Random(20261214)
    for n in range(1,13):
        for d in range(1,7):
            # Arbitrary varying subspaces (including dependencies, zero
            # and non-coordinate bases) rather than the uniform model.
            bases=[]
            for _ in range(n):
                a=[[rng.randint(-4,4) for j in range(d)] for i in range(rng.randrange(d+3))]
                bases.append(a)
            cols=path(bases,d)
            assert rank(cols,(n+1)*d)==sum(rank(a,d) for a in bases)
            w=[rng.randint(-31,31) for _ in range((n+1)*d)]
            c,es=coords(w,d,n)
            assert assemble(c,es,d)==w
            # All labels are reflected, not just total dimension.
            for col in cols:
                charge,edge=coords(col,d,n)
                assert not any(charge)
                assert all(rank(b+[e],d)==rank(b,d) for b,e in zip(bases,edge))
    print("72 heterogeneous exact-Q subspace/coordinate-return tests")

def divisors(n): return [i for i in range(1,n+1) if n%i==0]
def phi(n): return sum(gcd(i,n)==1 for i in range(1,n+1))
def mu(n):
    k=n; sign=1; a=2
    while a*a<=k:
        if k%a==0:
            k//=a; sign=-sign
            if k%a==0: return 0
        a+=1
    return -sign if k>1 else sign

def cyclic_suite():
    checks=0
    for m in range(1,49):
        # Permutation coefficients of E_r and signed projector P_d,
        # evaluated on the regular cyclic representation with actual
        # shift matrices. Independent of the totient proof.
        def avg(r):
            return [Fraction(r,m) if i%r==0 else Fraction(0) for i in range(m)]
        E={r:avg(r) for r in divisors(m)}
        P={d:[sum(mu(d//r)*E[r][i] for r in divisors(d)) for i in range(m)] for d in divisors(m)}
        def conv(a,b): return [sum(a[j]*b[(i-j)%m] for j in range(m)) for i in range(m)]
        for d,a in P.items():
            assert conv(a,a)==a
            assert a[0]*m==phi(d) # trace on regular rational cyclic rep
            for e,b in P.items():
                if d!=e: assert not any(conv(a,b))
        assert [sum(a[i] for a in P.values()) for i in range(m)]==[1]+[0]*(m-1)
        for r in divisors(m):
            assert [sum(P[d][i] for d in divisors(r)) for i in range(m)]==E[r]
            # dimension counts for actual invariant augmentation plus
            # arbitrary base and primitive residual dimensions.
            for base in range(4):
                for primitive in range(4):
                    dims={d:(base if d==1 else phi(d)*primitive) for d in divisors(m)}
                    assert sum(dims[d] for d in divisors(r))==base+(r-1)*primitive
                    checks+=1
    print("Cyclic signed convolution, idempotents, invariant counts m=1..48:",checks)

if __name__=="__main__":
    partition_suite()
    heterogeneous_suite()
    cyclic_suite()
