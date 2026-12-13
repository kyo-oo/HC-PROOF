#!/usr/bin/env python3
"""Exact finite checks of GST signed matching births and D-fold returns.
The universal derivation is proof.md; these checks are not the proof.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, prod


def ballot_words(n, k):
    return [j for j in combinations(range(n), k)
            if all(v + 1 >= 2*(i+1) for i, v in enumerate(j))]


def wave(n, j):
    right = set(j)
    stack, pairs = [], []
    for i in range(n):
        if i in right:
            pairs.append((stack.pop(), i))
        else:
            stack.append(i)
    w = {(): 1}
    for a, b in pairs:
        w = {tuple(sorted((*s, i))): c*sign for s, c in w.items()
             for i, sign in ((a,1),(b,-1))}
    return w


def add_to(out, key, c):
    out[key] += c
    if not out[key]:
        del out[key]


def down(w):
    v = defaultdict(int)
    for s,c in w.items():
        for i in s:
            add_to(v, tuple(j for j in s if j != i), c)
    return dict(v)


def up(n,w):
    v = defaultdict(int)
    for s,c in w.items():
        for i in range(n):
            if i not in s:
                add_to(v,tuple(sorted((*s,i))),c)
    return dict(v)


def compositions_bounded(ds,k):
    return [r for r in product(*(range(d+1) for d in ds)) if sum(r)==k]


def return_packet(ds,w):
    loc = [i for i,d in enumerate(ds) for _ in range(d)]
    out = defaultdict(Fraction)
    for s,c in w.items():
        r = tuple(sum(loc[j]==i for j in s) for i in range(len(ds)))
        f = prod(factorial(d)//factorial(d-a) for d,a in zip(ds,r))
        add_to(out,r,Fraction(c,f))
    return dict(out)


def up_block(ds,w):
    out=defaultdict(Fraction)
    for s,c in w.items():
        for i,(a,d) in enumerate(zip(s,ds)):
            if a < d:
                r=list(s); r[i]+=1
                add_to(out,tuple(r),c)
    return dict(out)


def rank_mod(vectors,q):
    rows={}
    for v in vectors:
        v={i:(c.numerator*pow(c.denominator,-1,q))%q for i,c in v.items()}
        v={i:c for i,c in v.items() if c}
        while v:
            i=min(v); c=v[i]
            if i not in rows:
                rows[i]={j:(a*pow(c,-1,q))%q for j,a in v.items()}
                break
            for j,a in rows[i].items():
                v[j]=(v.get(j,0)-c*a)%q
                if v[j]==0: del v[j]
    return len(rows)


def catalan(m):
    return comb(2*m,m)//(m+1)


def mixed_primitive_waves(m,r):
    """Formal coordinates of actual original-product graph and divisor factors.
    A pair with a graph has state >=4; coordinate states are two bit flags.
    Independent factor graph classes are the owner's proven Gram basis.
    """
    for t in range(m+1):
        for frozen in combinations(range(m),t):
            frozen=set(frozen)
            active=[2*i+j for i in range(m) if i not in frozen for j in (0,1)]
            for labels in product(range(4,4+r),repeat=t):
                base=[0]*m
                for i,l in zip(sorted(frozen),labels): base[i]=l
                for j in ballot_words(len(active),len(active)//2):
                    out={}
                    for s,c in wave(len(active),j).items():
                        state=base.copy()
                        for k in s:
                            i=active[k]; state[i//2]|=1<<(i%2)
                        out[tuple(state)]=Fraction(c)
                    yield out


def check_mixed():
    for r in (1,2):
        for m in range(1,7):
            expected=sum(comb(m,t)*r**t*catalan(m-t) for t in range(m+1))
            old=catalan(m)+(r+1)**m-1
            v=list(mixed_primitive_waves(m,r))
            assert len(v)==expected
            for q in (17,19,101): assert rank_mod(v,q)==expected
            # Cross-check primitive rank via local degree polynomial.
            p=[1]
            for _ in range(m):
                out=[0]*(len(p)+2)
                for j,c in enumerate(p):
                    for k,d in enumerate((1,2+r,1)): out[j+k]+=c*d
                p=out
            assert p[m]-p[m-1]==expected
            print('Mixed graph blocks',m,'graph rank per block',r,
                  'old',old,'new',expected,flush=True)


def main():
    total=0
    for n in range(1,15):
        for k in range(n//2+1):
            js=ballot_words(n,k)
            assert len(js)==comb(n,k)-(comb(n,k-1) if k else 0)
            for j in js:
                w=wave(n,j)
                assert max(w)==j and w[j]==(-1)**k
                assert not down(w)
                # U-power relation by finite recurrence (exact integers).
                for _ in range(n-2*k+1): w=up(n,w)
                assert not w
                total+=1
        print('Boolean slots',n,'verified',flush=True)
    print('Total matching packets checked:',total,flush=True)
    targets=[(1,1),(2,2),(3,2,1),(4,3,2),(6,3,2),(3,3,3,3),(4,4,4),(2,2,2,2,2,2),(5,4,3,2)]
    for ds in targets:
        n=sum(ds)
        ranks=[]
        for k in range(n//2+1):
            result=[]
            js=ballot_words(n,k)
            expect=len(compositions_bounded(ds,k))-(len(compositions_bounded(ds,k-1)) if k else 0)
            for j in js:
                w=wave(n,j)
                v=return_packet(ds,w)
                assert return_packet(ds,up(n,w))==up_block(ds,v)
                result.append(v)
                for _ in range(n-2*k+1): v=up_block(ds,v)
                assert not v
            for q in (17,19,101):
                assert rank_mod(result,q)==expect, (ds,k,q,expect)
            ranks.append(expect)
        print('Emergent dimensions',ds,'primitive ranks',ranks,flush=True)
    check_mixed()
    print('PASS: exact cancellation, unit pivots, return, mixed graph and rank over three good primes')

if __name__=='__main__': main()
