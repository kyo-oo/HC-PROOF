"""Exact finite checks for the W02/W03 localization execution.

Checks only the incidence-dimension arithmetic and affine group model.
The geometric closedness, descent and cover arguments are in the notes.
"""
from itertools import product
from math import comb, factorial

for p in range(2,9):
    for m in (10,25,100,400):
        s=m**p
        k=next(k for k in range(1,m) if comb(k+p,p)**2-1>=s)
        assert k==1 or comb(k-1+p,p)**2-1<s
        assert comb(k+p,p)**2-1>=s
        print('degree-descent',p,m,s,k,comb(k+p,p)**2-1)

for q in (3,5,7):
    points=list(product(range(q), repeat=4))
    # t_v(x)=x+x_2 e_1, for v=e_1 and the standard symplectic pairing.
    def lift(x,b):
        return ((x[0]+x[1]+b)%q,*x[1:])
    fixed=[{x for x in points if lift(x,b)==x} for b in range(q)]
    assert all(len(s)==q**3 for s in fixed)
    assert all(not (fixed[b]&fixed[c])
               for b in range(q) for c in range(b))
    assert len(set.union(*fixed))==q**4
    for b,c in product(range(q),repeat=2):
        def inverse(x):
            return ((x[0]-x[1]-c)%q,*x[1:])
        for x in points:
            assert lift(inverse(x),b)==((x[0]+b-c)%q,*x[1:])
    print('parallel-lifts',q,[len(s) for s in fixed],q**4)

# Coordinate complete intersection period: choose one member of each
# paired variable in alpha, and its complementary variable in ell^p.
for p in range(2,9):
    c=[1,2]*p
    coefficient=0
    for choice in product((0,1),repeat=p):
        term=(-1)**sum(choice)
        for j,a in enumerate(choice):
            term*=c[2*j+1-a]
        coefficient+=term
    assert coefficient==1
    print('calibrated-target-period',p,factorial(p)*coefficient)
