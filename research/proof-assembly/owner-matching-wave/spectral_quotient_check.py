#!/usr/bin/env python3
"""Exact Gaussian CM block-circulant spectral witnesses for small affine quotients.
Uses integer arithmetic in Q(zeta_lcm(4,m)), not numerical eigenvalues.
The all-m proof is the nonzero-polynomial argument in quotient-return.md.
"""
from itertools import combinations
from math import lcm, comb
from random import Random
from functools import lru_cache

@lru_cache(None)
def cyclotomic(n):
    p=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d: continue
        q=cyclotomic(d); f=p.copy(); v=[0]*(len(p)-len(q)+1)
        for j in range(len(f)-1,len(q)-2,-1):
            c=f[j]; k=j-len(q)+1; v[k]=c
            for i,b in enumerate(q): f[i+k]-=c*b
        assert not any(f)
        p=v
    return p

class Cyclotomic:
    def __init__(self,n):
        self.n=n
        self.mod=cyclotomic(n); self.d=len(self.mod)-1
        self.zero=(0,)*self.d; self.one=(1,)+(0,)*(self.d-1)
        self.powers=[self.reduce([0]*k+[1]) for k in range(n)]
    def reduce(self,x):
        x=list(x)+[0]*max(0,self.d-len(x))
        for j in range(len(x)-1,self.d-1,-1):
            c=x[j]
            if c:
                for k,v in enumerate(self.mod[:-1]):x[j-self.d+k]-=c*v
        return tuple(x[:self.d])
    def add(self,a,b):return tuple(x+y for x,y in zip(a,b))
    def scale(self,a,c):return tuple(c*x for x in a)
    def mul(self,a,b):
        x=[0]*(2*self.d-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):x[i+j]+=u*v
        return self.reduce(x)
    def root(self,k):return self.powers[k%self.n]


def eigs(K,m,blocks):
    out={1:[], -1:[]}
    for a,b in blocks:
        for sign in (1,-1):
            for k in range(m):
                val=K.one
                for j in range(m):
                    u=K.root(K.n//m*k*j)
                    v=K.root(K.n//m*k*j+K.n//4)
                    val=K.add(val,K.scale(u,m*a[j]))
                    val=K.add(val,K.scale(v,m*sign*b[j]))
                out[sign].append(val)
    return out


def subset_prods(K,xs,p):
    out=[]
    for cs in combinations(xs,p):
        a=K.one
        for x in cs:a=K.mul(a,x)
        out.append(a)
    return out


def verify(K,m,ev):
    if K.zero in ev[1]+ev[-1]:return None
    seen=set(); counts=[]
    for p in range(2*m+1):
        plus=subset_prods(K,ev[1],p); minus=subset_prods(K,ev[-1],p)
        for a in plus:
            for b in minus:
                c=K.mul(a,b)
                if c in seen:return None
                seen.add(c)
        counts.append(len(seen))
    assert len(seen)==comb(4*m,2*m)
    return len(seen)


def main():
    rnd=Random(20261213)
    for m in (2,3,4,5):
        K=Cyclotomic(lcm(4,m))
        for trial in range(1,101):
            blocks=[([rnd.randint(-7,7) for _ in range(m)],
                      [rnd.randint(-7,7) for _ in range(m)]) for _ in range(2)]
            n=verify(K,m,eigs(K,m,blocks))
            if n is not None:
                print('m',m,'trial',trial,'exact distinct full Hodge monomial eigenvalues',n,
                      'Gaussian coefficients',blocks,flush=True)
                break
        else:raise AssertionError(('failed finite witness search',m))
    print('PASS: full spectrum in exact cyclotomic coordinates; affine congruence built into form')

if __name__=='__main__':main()
