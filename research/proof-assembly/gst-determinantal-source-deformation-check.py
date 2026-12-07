"""Exact finite checks of the cohomological range and root coefficient.

The all-rank cohomology/obstruction theorem is proved in the companion
note; this checks its index bounds and the explicit family period, not
the underlying geometric existence assertions.
"""
from itertools import product
from math import prod

def ranges(p,a):
    n=2*p;r=a+p-1
    for j in range(2,r+1):
        if a==1 or j>=a+1:
            assert n+a-1-(j-2)>=p+2
    if a>=2:
        for j in range(1,r+1):
            q=0 if j==1 else a-2 if j==a else a-1 if j>a else None
            if q is not None:
                assert n+q-(j-1)>=p+1

def coeff(p):
    r=2**(p-1)
    target=prod(range(r-p+1,r+1))//(2**(p-1))
    assert target*2**(p-1)==prod(range(r-p+1,r+1))
    return target

def exact_multilinear(p):
    # In the truncated ring all factor degrees >1 are zero. Independent
    # root variables are specialized to x_(i,0)=1, x_(i,1)=0 in their
    # own degree-one variable, which computes the coefficient of the
    # product of first Chern classes by independent label symmetry.
    # Dynamic elementary-symmetric multiplication, keeping squarefree
    # factor monomials only. Total subset degree implies chosen slots.
    r=2**(p-1); c=[0]*(1<<p);c[0]=1
    for eps in product((0,1), repeat=p-1):
        bits=[0]+[i+1 for i,e in enumerate(eps) if e==0]
        new=c.copy()
        for mask,v in enumerate(c):
            for i in bits:
                if not (mask>>i)&1:
                    new[mask|(1<<i)]+=v
        c=new
    return c[-1]

if __name__=='__main__':
    count=0
    for p in range(2,101):
        for a in range(1,101):
            ranges(p,a);count+=1
    print('PASS exact Koszul total-degree bounds:',count,'rank/dimension pairs')
    for p in range(2,10):
        c=coeff(p);v=exact_multilinear(p);assert v==c,(p,v,c)
        print(f'p={p}, rank={2**(p-1)}, coefficient={c}, period={-36*c}')
