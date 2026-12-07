"""Exact Hilbert series coefficients of the actual residue source loci."""
from math import comb
from itertools import product


def hilbert_coeff(n, degrees, d):
    # n variables; multiply numerator factors, truncate to target degree.
    a=[1]+[0]*d
    for e in degrees:
        for j in range(d,e-1,-1): a[j]-=a[j-e]
    return sum(v*comb(d-j+n-1,n-1) for j,v in enumerate(a) if v)

for p,c in product([3,5,7,11],[2,3,4]):
    k=(p-1)//2; d=p*c; n=p+1
    a=[i*c for i in range(1,k+1)]+[p]
    degrees=[x for y in a for x in (y,d-y)]
    codim=hilbert_coeff(n,degrees,d)
    ambient=comb(d+n-1,n-1)
    moduli_dim=ambient-codim-n*n
    # The GL_n coordinate orbit has dimension at most n^2 in affine
    # polynomial space, including scalar changes of F.
    assert moduli_dim>0
    print(p,c,'d',d,'codim',codim,'moduli lower bound',moduli_dim)
