"""Arithmetic checks of the paired norm formula; independent of geometry."""
from math import gcd, lcm
from itertools import product

def val(x,p):
    assert x
    k=0
    while x%p==0:
        x//=p
        k+=1
    return k

cases=0
for p in (3,5,7,11,13):
    for a in range(1,5):
        n=p**a
        for m,k in product((1,2,p,p*p,n,2*n,p*n),repeat=2):
            g=gcd(m,k)
            b,c=k//g,-m//g
            assert b*m+c*k==0
            slope=b*m-c*k
            assert slope==2*lcm(m,k)
            assert val(slope,p)==max(val(m,p),val(k,p))
            for square,unit,left,right in product((0,1,p+1),(1,p+1),(0,1,2),(0,p,3)):
                def read(weight,t,d):
                    return (2*n*d-n*weight*(square+2*t*unit))%(n*n)
                z=b*read(m,1,left)+c*read(k,-1,right)
                assert z%n==0
                assert (z//n-2*(b*left+c*right)+2*slope*unit)%n==0
                if (b*left+c*right)%n==0 and slope%n:
                    assert val(z,p)==a+val(slope,p)
                exceptional=[t for t in range(p) if (square+2*t*unit)%p==0]
                assert len(exceptional)==1
                cases+=1
print("OK",cases,"paired tests")
