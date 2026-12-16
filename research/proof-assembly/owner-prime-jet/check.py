"""Exact integer and finite-field checks; not a geometry proof."""
from math import comb
from itertools import product
from fractions import Fraction
from random import Random


def jet(m, k):
    assert 0 <= k < m
    return [(-1)**(k-i)*comb(k,i) if i <= k else 0
            for i in range(m)]


def delta(v):
    return [v[i-1]-v[i] for i in range(len(v))]


def red(v, p):
    return [x % p for x in v]


def push(v, d):
    assert len(v) % d == 0
    return [sum(v[i::d]) for i in range(d)]


def pull(v, m):
    assert m % len(v) == 0
    return v * (m // len(v))


def rank_mod(cols,p):
    """Incremental exact column elimination, no floats."""
    pivots = {}
    for col in cols:
        v=red(col,p)
        for i in sorted(pivots):
            if v[i]:
                a=v[i]
                v=[(x-a*y)%p for x,y in zip(v,pivots[i])]
        nz=next((i for i,x in enumerate(v) if x),None)
        if nz is not None:
            inv=pow(v[nz],-1,p)
            pivots[nz]=[(x*inv)%p for x in v]
    return len(pivots)


def packet(m, lab, p):
    out=[0]*m
    for i, x in enumerate(lab):
        if not x:
            continue
        assert i < m-1
        out=[(a+x*b)%p for a,b in zip(out,jet(m,m-1-i))]
    return out


def inverse_exact(M):
    c=len(M)
    a=[[Fraction(x) for x in row]+[Fraction(i==j) for j in range(c)]
       for i,row in enumerate(M)]
    for j in range(c):
        pivot=next(i for i in range(j,c) if a[i][j])
        a[j],a[pivot]=a[pivot],a[j]
        q=a[j][j]
        a[j]=[x/q for x in a[j]]
        for i in range(c):
            if i != j and a[i][j]:
                q=a[i][j]
                a[i]=[x-q*y for x,y in zip(a[i],a[j])]
    return [row[c:] for row in a]


def verify_batch():
    rng=Random(1057)
    checks=0
    for p,m in [(2,8),(3,9),(5,25),(7,49),(11,11)]:
        for c in range(1,min(m,10)):
            # Descending jet J_(m-1-i) in target coordinate i.
            # Arbitrary large integral carry in every actual read.
            for _ in range(5):
                M=[[jet(m,m-1-i)[m-1-j]+p*rng.randint(-10**6,10**6)
                    for j in range(c)] for i in range(c)]
                assert all(M[i][i]%p==1 for i in range(c))
                assert all(M[i][j]%p==0 for i in range(c) for j in range(i))
                Q=inverse_exact(M)
                assert all(sum(M[i][k]*Q[k][j] for k in range(c))==int(i==j)
                           for i in range(c) for j in range(c))
                checks+=1
    return checks


def run():
    integer=0
    for m in range(2,81):
        for k in range(m):
            v=jet(m,k)
            assert v[k]==1 and not any(v[k+1:])
            assert sum(v)==(1 if k==0 else 0)
            if k+1<m:
                assert delta(v)==jet(m,k+1)
            integer+=1
    ranks=transfers=preimages=0
    for p,rmax in [(2,6),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1)]:
        for r in range(1,rmax+1):
            m=p**r
            jets=[red(jet(m,k),p) for k in range(m)]
            assert not any(red(delta(jets[-1]),p))
            assert jets[-1]==[1]*m
            for j in range(m):
                assert rank_mod(jets[j+1:],p)==m-1-j
                ranks+=1
            for a in range(1,r+1):
                d=p**a
                for k in range(d):
                    assert red(pull(jet(d,k),m),p)==jets[m-d+k]
                    transfers+=1
                for k in range(m):
                    assert red(push(jets[k],d),p)==(
                        red(jet(d,k),p) if k<d else [0]*d)
                    transfers+=1
            # Actual finite higher-world preimages under backward shift.
            # Use deterministic signed packets, varying depth.
            for depth,length in product(range(1,7),range(1,min(5,m))):
                labels=[(i*i+depth+1)%p for i in range(length)]
                if len(labels)>m-1:
                    continue
                M=m
                while M-1<len(labels)+depth:
                    M*=p
                original=packet(m,labels,p)
                lifted=packet(M,[0]*depth+labels,p)
                for _ in range(depth):
                    lifted=red(delta(lifted),p)
                assert lifted==red(pull(original,M),p)
                preimages+=1
    print(f"integer unit receipts: {integer}")
    print(f"exact prime-power modular tail ranks: {ranks}")
    print(f"push / pull wave equations: {transfers}")
    print(f"recursive finite-world preimages: {preimages}")
    print(f"exact original inverse batches with arbitrary carries: {verify_batch()}")
    print("all exact checks passed")


if __name__ == '__main__':
    run()
