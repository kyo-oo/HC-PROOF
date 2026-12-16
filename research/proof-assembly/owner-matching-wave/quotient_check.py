#!/usr/bin/env python3
"""Exact independent audit of affine return periods and invariant native ranks."""
from collections import defaultdict
from fractions import Fraction
from math import gcd
from check import mixed_primitive_waves, rank_mod


def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c


def invariant_poly(m,r):
    total=[0]*(2*m+1)
    for a in range(m):
        d=gcd(m,a); c=m//d
        p=[0]*(2*c+1); p[0]=p[2*c]=1; p[c]=2+r
        term=[1]
        for _ in range(d):term=mul(term,p)
        total=[x+y for x,y in zip(total,term)]
    assert all(x%m==0 for x in total)
    return [x//m for x in total]


def rotate(s,a): return s[a:]+s[:a]


def average(v,m):
    result=defaultdict(Fraction)
    for s,c in v.items():
        for a in range(m):
            result[rotate(s,a)]+=c
    return {s:c/m for s,c in result.items() if c}


def full_hodge_rank(m,b,p):
    # Each residue occurs b times among the positive (and negative) CM slots.
    counts=[[0]*m for _ in range(p+1)]
    counts[0][0]=1
    for r in range(m):
        for _ in range(b):
            for k in range(p,0,-1):
                for j in range(m):
                    counts[k][(j+r)%m]+=counts[k-1][j]
    return sum(counts[p][r]*counts[p][-r%m] for r in range(m))

def main():
    tests=0
    for m in range(2,161):
        for k in range(1,m*m):
            assert (k//gcd(m,k))%m
            tests+=1
    print('No premature affine returns in',tests,'exact integer tests',flush=True)
    for r in (1,2):
        for m in range(2,9):
            p=invariant_poly(m,r)
            expected=p[m]-p[m-1]
            if m<=6:
                v=[average(w,m) for w in mixed_primitive_waves(m,r)]
                for q in (17,19,101):
                    assert rank_mod(v,q)==expected, (m,r,q,expected)
            print('quotient dim',2*m,'graph modes',r,'primitive count',expected,
                  'rank verified' if m<=6 else 'trace count',flush=True)
    from itertools import combinations
    from collections import Counter
    for b in (1,2):
        for m in range(2,9):
            n=m*b
            ranks=[full_hodge_rank(m,b,p) for p in range(n+1)]
            assert ranks==ranks[::-1]
            if n<=12:
                for p in range(n+1):
                    c=Counter(sum(s)%m for s in combinations([r for r in range(m) for _ in range(b)],p))
                    assert sum(c[r]*c[-r%m] for r in range(m))==ranks[p]
            print('full quotient dim',n,'middle weight rank',ranks[n//2],flush=True)
    assert full_hodge_rank(5,2,5)==12704
    assert full_hodge_rank(8,2,8)==20705236
    print('PASS: period arithmetic, invariant traces, explicit averaged-packet rank, full quotient ranks')

if __name__=='__main__': main()
