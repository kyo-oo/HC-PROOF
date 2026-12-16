"""Construct the exact even-support Tate atoms by integral descent.
No geometric algebraicity of the new atoms is assumed or claimed.
"""
from collections import Counter
from itertools import combinations
from math import gcd,prod
from sympy import factorint
import importlib.util,pathlib
sp=importlib.util.spec_from_file_location('aux',pathlib.Path(__file__).with_name('gst-fermat-torsion-auxiliary-lift.py'));aux=importlib.util.module_from_spec(sp);sp.loader.exec_module(aux)

def clean(v):return {k:a for k,a in v.items() if a}
def negkey(key,ms):
    T,x=key;return T,tuple(-a%m for a,m in zip(x,ms))
def delta(v,s,ms):
    out=Counter(v)
    for k,a in v.items():out[negkey(k,ms)]+=(-1 if s%2==0 else 1)*a
    return clean(out)
def boundary(v,ps,ks,ms,units):
    out=Counter()
    for (T,x),a in v.items():
        for pos,i in enumerate(T):
            b=(-1)**pos*a;U=T[:pos]+T[pos+1:]
            for u in units[i]:
                z=list(x);z[i]=u;out[U,tuple(z)]+=b
            for e,c in ((ks[i],-b),(ks[i]-1,b)):
                z=tuple(y*ps[i]**e%m for y,m in zip(x,ms));out[U,z]+=c
    return clean(out)
def solve_delta(v,s,ms):
    result={}
    for key,a in v.items():
        neg=negkey(key,ms)
        assert key!=neg,'nonempty support must be free'
        assert v.get(neg)==(-1 if s%2==0 else 1)*a
        if key<neg:result[key]=a
    assert delta(result,s,ms)==v
    return result

def atom(ms,T=None):
    ps=[next(iter(factorint(m))) for m in ms];ks=[factorint(m)[p] for p,m in zip(ps,ms)]
    assert all(m>2 and m==p**k for m,p,k in zip(ms,ps,ks)) and len(set(ps))==len(ps)
    r=len(ms);units=[[a for a in range(1,m) if gcd(a,m)==1] for m in ms]
    T=tuple(range(r)) if T is None else tuple(T);assert len(T)>0 and len(T)%2==0
    z={(T,(0,)*r):1};assert not delta(z,len(T),ms)
    for s in range(len(T)-1,-1,-1):
        b=boundary(z,ps,ks,ms,units)
        if s%2:b={k:-v for k,v in b.items()}
        z=solve_delta(b,s,ms)
    d=prod(ms);v=Counter()
    for (S,x),a in z.items():
        assert not S
        aux.add_e(v,d,sum(y*(d//m) for y,m in zip(x,ms)),a)
    t=[]
    for a,c in sorted(v.items()):t += [a if c>0 else d-a]*abs(c)
    if len(t)%2:
        assert d%2==0;t.append(d//2)
    assert len(t)>=4 and aux.hodge(d,t),(ms,T,t)
    return d,tuple(t)

def verify(d):
    ms=[p**k for p,k in factorint(d).items() if p**k>2];r=len(ms)
    B=aux.dist_basis(d);n0=len(B.terms);atoms=[]
    for s in range(2,r+1,2):
        for T in combinations(range(r),s):
            # Prove minimal-conductor transfer is independent by using
            # exactly the atoms at the minimal exponents, then scaling.
            qs=[next(iter(factorint(ms[i]))) for i in T];mins=[4 if p==2 else p for p in qs]
            d0,t=atom(mins);t=tuple(d//d0*x for x in t)
            assert aux.hodge(d,t)
            w=aux.mask(d,t);assert B.witness(w) is None,(d,T,t)
            B.add(w,('T',t));atoms.append((T,t))
    assert len(atoms)==len(B.terms)-n0==(2**(r-1)-1 if r else 0)
    print('degree',d,'nontrivial primes',r,'new atoms',len(atoms),'lengths',[len(t) for _,t in atoms],flush=True)
    if d in (35,420):
        for T,t in atoms:print(' ',T,t,flush=True)

if __name__=='__main__':
    import sys
    for d in (12,20,35,60,105,210,420,840,1260,1155,2310,4620):verify(d)
    if "--extended" in sys.argv:verify(60060)
