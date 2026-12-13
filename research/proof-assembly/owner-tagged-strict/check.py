"""Exact finite checks of the owner elliptic-tag strict return.

This checks the torsor point model and the independent exterior
occupation signs. No numerical approximation to Hodge theory.
"""
from itertools import combinations,product
from collections import Counter
from random import Random
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"owner-nonabelian-reserve"))
from check import symmetric,choose_blocks,subgroup_block,identity,trace_hodge

def action(G,blocks,M):
    n=sum(len(r) for m,r,P,C in blocks)
    def act(g,x):
        y=[0]*n; off=0
        for m,r,P,C in blocks:
            for i,j in enumerate(P[g]):
                y[off+j]=(x[off+i]+(M//m)*C[g][i])%M
            off+=len(r)
        return tuple(y)
    return act

def collision_check():
    G=symmetric(3); _,gens=choose_blocks(G)
    blocks=[subgroup_block(G,g) for g in gens]
    M=42; n=5; d=len(G)
    act=action(G,blocks,M)
    def q(x): return min(act(g,x) for g in G)
    def read(x): return d*sum(x)%M
    def shift(x,j): return tuple((v+j)%M for v in x)
    def f(x):
        y=list(x)
        y[0]=(x[0]+x[2])%M
        y[1]=(x[1]-x[2])%M
        return tuple(y)
    def translation_class(x): return min(q(shift(x,j)) for j in range(M))
    rng=Random(12447)
    patterns=Counter()
    for x in list(product(range(3),repeat=n))+[tuple(rng.randrange(M) for _ in range(n)) for _ in range(3000)]:
        sheets={act(g,x) for g in G}
        assert len(sheets)==d
        images=Counter(q(f(y)) for y in sheets)
        assert len({read(y) for y in images})==1
        pattern=tuple(sorted(images.values(),reverse=True));patterns[pattern]+=1
        tags=[q(shift(y,j)) for y,w in images.items() for j in range(w)]
        assert len(tags)==d and len(set(tags))==d
        assert Counter(translation_class(z) for z in tags)==Counter(
            {a:sum(w for z,w in images.items() if translation_class(z)==a)
             for a in {translation_class(z) for z in images}})
    assert any(len(p)<d for p in patterns)
    print('non-equivariant S3 shear, exact finite left-fiber readouts:',sum(patterns.values()))
    print('collision profiles:',sorted(patterns.items()))
    print('all fiber counts and translation-invariant scores preserved')

def parity_perm(seq):
    return (-1)**sum(seq[i]>seq[j] for i in range(len(seq)) for j in range(i+1,len(seq)))

def occupation_move(g,pair):
    a,b=pair
    x=tuple(g[i] for i in a);y=tuple(g[i] for i in b)
    return (tuple(sorted(x)),tuple(sorted(y))),parity_perm(x)*parity_perm(y)

def cover_perms(G,blocks,copies=1):
    out=[]
    for g in G:
        p=[];off=0
        for _ in range(copies):
            for m,r,P,C in blocks:
                p.extend(off+j for j in P[g]);off+=len(r)
        out.append(tuple(p))
    return out

def orbit_compression():
    G=symmetric(3);_,gens=choose_blocks(G)
    blocks=[subgroup_block(G,g) for g in gens]
    perms=cover_perms(G,blocks,2)
    n=10
    # Independently enumerate signed exterior orbits and compare the
    # invariant dimension with the exterior character trace.
    from math import comb
    trace=trace_hodge(G,blocks*2)
    for p in range(6):
        parts=list(combinations(range(n),p))
        unseen=set(product(parts,repeat=2))
        live=[];dead=0
        while unseen:
            a=next(iter(unseen))
            chars={}
            for g in perms:
                b,s=occupation_move(g,a)
                chars.setdefault(b,set()).add(s)
            unseen-=chars.keys()
            if any(len(ss)>1 for ss in chars.values()):
                dead+=1
            else:
                live.append({b:next(iter(ss)) for b,ss in chars.items()})
        assert len(live)==trace[p]
        # Compressed ambient rank-one matrix unit at chosen
        # representative of each orbit maps exactly one invariant
        # line, with nonzero scalar reciprocal orbit size.
        assert all(v[min(v)] in (-1,1) and len(G)%len(v)==0 for v in live)
        print('double S3 weight',p,'cover rank',comb(n,p)**2,
            'invariant rank',len(live),'dead signed orbits',dead,
            'unrestricted compression dimension',len(live)**2,flush=True)

def shear_check():
    # Mod 17 the two Gaussian embeddings are +/-4.
    # Use exact arithmetic on paired 2-dimensional coordinates.
    q=17;a=4;b=-4
    I=[[int(i==j) for j in range(4)] for i in range(4)]
    P=[[0]*4 for _ in range(4)];Q=[[0]*4 for _ in range(4)];R=[[0]*4 for _ in range(4)]
    for i in range(2):
        P[i][i+2]=1;Q[2*i][2*i+1]=1
    for i in range(4):
        for j in range(4):
            R[i][j]=sum(P[i][k]*Q[k][j] for k in range(4))
    def T(a,b):return [[(I[i][j]+a*P[i][j]+b*Q[i][j]+a*b*R[i][j])%q for j in range(4)] for i in range(4)]
    def sub(A,B):return [[(x-y)%q for x,y in zip(r,s)] for r,s in zip(A,B)]
    def scale(t,A):return [[t*x%q for x in r] for r in A]
    d1=sub(T(1,1),T(-1,-1));d2=sub(T(a,b),T(-a,-b))
    inv=pow(2*(a-b)%q,-1,q)
    assert scale(inv,sub(d2,scale(b,d1)))==P
    assert scale(inv,sub(scale(a,d1),d2))==Q
    print('independent plus and minus signed shear recovered exactly mod 17')

if __name__=='__main__':
    shear_check()
    collision_check()
    orbit_compression()
    print('PASS: signed CM shear, tagged strict multiplicity, independent compressed rank-one sectors')
