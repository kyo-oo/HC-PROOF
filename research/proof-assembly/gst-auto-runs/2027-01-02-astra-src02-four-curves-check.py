"""Check the fixed three-coordinate form and lift without enumerating prime powers."""
from itertools import product


def dot(v,w):
    return sum(a*b for a,b in zip(v,w,strict=True)) + sum(v)*sum(w)


def add(v,scale,w):
    return tuple(a+scale*b for a,b in zip(v,w,strict=True))


def check(p,k):
    basis = [(1,0,0),(0,1,0),(0,0,1)]
    v = next(t for t in product(range(p),repeat=3) if any(t) and dot(t,t)%p==0)
    b = next(w for w in basis if dot(v,w)%p)
    m=p
    for _ in range(1,k):
        step = -(dot(v,v)//m)*pow(2*dot(v,b),-1,p) % p
        v=add(v,m*step,b)
        m*=p
        assert dot(v,v)%m==0
    y=tuple(t*pow(dot(v,b),-1,m)%m for t in b)
    w=add(y,-dot(y,y)*pow(2,-1,m),v)
    assert dot(w,w)%m==0 and dot(v,w)%m==1
    for norm in [0,1,2,p,m-1,37]:
        t=add(v,norm*pow(2,-1,m),w)
        assert dot(t,t)%m == norm%m and dot(t,w)%m==1
        coeff = (*t,-sum(t))
        assert sum(coeff)==0 and sum(x*x for x in coeff)==dot(t,t)


if __name__ == "__main__":
    primes=[p for p in range(3,150,2) if all(p%d for d in range(2,int(p**0.5)+1))]
    for p in primes:
        for k in range(1,7):
            check(p,k)
    print("OK:",len(primes),"odd primes,",6*len(primes),"levels,",36*len(primes),"norm tests")
