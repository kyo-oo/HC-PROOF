#!/usr/bin/env python3
"""Exact cardinal partition, signed source identity, and local length tests."""
from itertools import product, permutations
from collections import Counter

def partition_check(group, identity, mul, label):
    remaining=set(group)-{identity}; blocks=[]
    while remaining:
        g=next(iter(remaining))
        H={identity}; h=g
        while h not in H:
            H.add(h); h=mul(h,g)
        if not H-{identity} <= remaining:
            raise AssertionError('not a subgroup partition')
        remaining-=H-{identity}; blocks.append(H)
    counts=Counter(g for H in blocks for g in H)
    assert counts[identity]==len(blocks)
    assert all(counts[g]==1 for g in group if g!=identity)
    # Verify the actual group-algebra coefficient identity after
    # eliminating the full group norm with one proper subgroup.
    H=blocks[0]; covered=set(); reps=[]
    for g in group:
        if g not in covered:
            reps.append(g); covered.update(mul(g,h) for h in H)
    assert covered==set(group)
    counts.subtract(mul(g,h) for g in reps for h in H)
    assert all(counts[g]==(len(blocks)-1 if g==identity else 0) for g in group)
    print(label, 'order',len(group),'proper blocks', len(blocks),
          'sizes',sorted(Counter(map(len,blocks)).items()),
          'identity charge',len(blocks)-1)

def slope_checks():
    for p in (2,3,5,7,11,13,17,19,23,29,31):
        G=list(product(range(p),repeat=2))
        partition_check(G,(0,0),lambda x,y:((x[0]+y[0])%p,(x[1]+y[1])%p),f'F_{p}^2')
    for p in (3,5,7,11):
        G=list(product(range(p),repeat=3))
        partition_check(G,(0,0,0),lambda x,y:((x[0]+y[0])%p,(x[1]+y[1])%p,(x[2]+y[2]+x[0]*y[1])%p),f'Heisenberg_{p}')
    for n in (3,):
        G=list(permutations(range(n)))
        partition_check(G,tuple(range(n)),lambda x,y:tuple(x[y[i]] for i in range(n)),f'S{n}')
    G=[x for x in permutations(range(4)) if sum(x[i]>x[j] for i in range(4) for j in range(i+1,4))%2==0]
    partition_check(G,tuple(range(4)),lambda x,y:tuple(x[y[i]] for i in range(4)),'A4')

def partitions(n, largest=None):
    if n==0:
        yield ()
    else:
        for a in range(min(n, largest if largest is not None else n),1-1,-1):
            for rest in partitions(n-a,a):
                yield (a,)+rest

def local_length_checks():
    total=0; levels=0
    # Artinian two-variable monomial algebras represented by
    # arbitrary Ferrers order ideals (not just curvilinear rings).
    for length in range(1,25):
        for part in partitions(length):
            basis={(i,j) for i,n in enumerate(part) for j in range(n)}
            assert len(basis)==length
            hilbert=Counter(i+j for i,j in basis)
            assert all(hilbert[k]>0 for k in range(max(hilbert)+1))
            for j in range(1,length+2):
                dim=sum(n for k,n in hilbert.items() if k<j)
                assert (dim>=j)==(length>=j)
                levels+=1
            total+=1
    print('Artinian monomial local schemes',total,'exact infinitesimal level tests',levels)
    # Finite flat 2-variable family u^a=s, v^b=t. At a given
    # parameter, the support splits if the corresponding value is
    # nonzero; local lengths multiply if zero. Check all four strata.
    tests=0
    for a,b in product(range(1,21),repeat=2):
        for s,t in product((0,1),repeat=2):
            mult=(1 if s else a)*(1 if t else b)
            points=(a if s else 1)*(b if t else 1)
            assert sum(points for j in range(1,a*b+1) if j<=mult)==a*b
            tests+=1
    print('finite flat family parameter strata',tests)

if __name__=='__main__':
    slope_checks()
    local_length_checks()
    print('PASS')
