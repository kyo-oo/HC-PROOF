"""Exact checks of the GST induced affine coset waves and ternary spectra."""
from itertools import permutations, product
from collections import Counter
from math import lcm
from fractions import Fraction
import argparse

def mul(g,h): return tuple(g[h[i]] for i in range(len(g)))
def inv(g): return tuple(g.index(i) for i in range(len(g)))
def parity(g): return sum(g[i]>g[j] for i in range(len(g)) for j in range(i+1,len(g)))%2
def identity(n): return tuple(range(n))
def powers(g):
    out=[identity(len(g))]
    h=g
    while h!=out[0]:
        out.append(h); h=mul(h,g)
    return out
def order(g): return len(powers(g))
def isprime(n): return n>1 and all(n%d for d in range(2,int(n**0.5)+1))
def conjugate(g,h): return mul(mul(g,h),inv(g))

def symmetric(n): return list(permutations(range(n)))
def alternating(n): return [g for g in symmetric(n) if not parity(g)]
def dihedral(n): return sorted({tuple((s*i+b)%n for i in range(n)) for s in (1,-1) for b in range(n)})

def subgroup_block(G,gen):
    """Left cosets of H=<gen>, each marked by its H-power residue."""
    H=powers(gen); m=len(H); idx={h:k for k,h in enumerate(H)}
    reps=[]; label={}
    for x in G:
        if x not in label:
            i=len(reps); reps.append(x)
            for h in H: label[mul(x,h)]=i
    P={}; C={}
    for g in G:
        p=[]; c=[]
        for x in reps:
            y=mul(g,x); j=label[y]
            p.append(j); c.append(idx[mul(inv(reps[j]),y)])
        P[g]=tuple(p); C[g]=tuple(c)
    return m,reps,P,C

def classes_of_prime_order(G):
    left={g for g in G if isprime(order(g))}
    classes=[]
    while left:
        g=min(left); cl={conjugate(h,g) for h in G}
        left-=cl; classes.append(cl)
    return classes

def choose_blocks(G):
    """Dimension-minimizing set cover among cyclic subgroup blocks."""
    classes=classes_of_prime_order(G)
    allsubgroups={}
    for g in G:
        H=frozenset(powers(g))
        allsubgroups.setdefault(H,g)
    best={}
    for H,g in allsubgroups.items():
        mask=sum(1<<i for i,cl in enumerate(classes) if H&cl)
        if mask:
            dim=len(G)//len(H)
            if mask not in best or dim<best[mask][0]:
                best[mask]=(dim,g)
    target=(1<<len(classes))-1
    dp={0:(0,[])}
    for _ in classes:
        for old,(d,path) in list(dp.items()):
            for mask,(dim,g) in best.items():
                new=old|mask
                if new not in dp or d+dim<dp[new][0]:
                    dp[new]=(d+dim,path+[g])
    return dp[target]

def cycles(p):
    seen=set()
    for i in range(len(p)):
        if i in seen: continue
        j=i; cyc=[]
        while j not in seen:
            seen.add(j);cyc.append(j);j=p[j]
        yield cyc

def check_group(name,G):
    e=identity(len(G[0]))
    dim,gens=choose_blocks(G)
    blocks=[subgroup_block(G,g) for g in gens]
    assert sum(len(r) for m,r,P,C in blocks)==dim
    checks=0
    for m,r,P,C in blocks:
        for g in G:
            for h in G:
                gh=mul(g,h)
                for i in range(len(r)):
                    assert P[gh][i]==P[g][P[h][i]]
                    assert C[gh][i]==(C[g][P[h][i]]+C[h][i])%m
                    checks+=1
    # An affine permutation has a fixed state iff each cycle has zero
    # total translation.  Any nonzero cycle defeats a fixed state.
    for g in G:
        if g==e: continue
        assert any(sum(C[g][i] for i in cyc)%m
                   for m,r,P,C in blocks for cyc in cycles(P[g]))
    print(name, 'order',len(G),'dimension',dim,'cyclic marks',[order(g) for g in gens],
          'exact cocycles',checks,flush=True)
    return dim,blocks

def s3_states(r=0):
    """Occupation labels in two trivial lines, sign line, std plane,
    and r additional fixed elliptic coordinates."""
    for bits in product(range(2),repeat=r+3):
        for k in range(3):
            typ='std' if k==1 else ('sign' if (bits[2]+(k==2))%2 else 'triv')
            yield bits+(k,),sum(bits)+k,typ

def check_s3_spectrum(extra=0):
    states=list(s3_states(extra)); n=5+extra
    ranks=[]
    for p in range(n+1):
        # Distinct ternary exponents for independent centralizer variables.
        exps=set(); invdim=0
        for a,pa,t in states:
            if pa!=p: continue
            for b,pb,u in states:
                if pb!=p or u!=t: continue
                exponent=sum(v*3**i for i,v in enumerate(a+b))
                assert exponent not in exps
                exps.add(exponent);invdim+=1
        ranks.append(invdim)
    assert ranks==ranks[::-1]
    return ranks

def char_trace_P(p,k):
    """trace on kth exterior power, via product of 1-(-t)^cyclelength"""
    a=[1]
    for c in cycles(p):
        b=[0]*(len(a)+len(c))
        for i,v in enumerate(a):
            b[i]+=v
            b[i+len(c)]-=(-1)**len(c)*v
        a=b
    return a[k] if k<len(a) else 0

def trace_hodge(G,blocks,extra=0):
    N=sum(len(r) for m,r,P,C in blocks)+extra
    perms=[]
    for g in G:
        p=[]; off=0
        for m,r,P,C in blocks:
            p.extend(off+j for j in P[g]); off+=len(r)
        p.extend(range(off,off+extra));perms.append(p)
    nums=[sum(char_trace_P(p,k)**2 for p in perms) for k in range(N+1)]
    assert all(a%len(G)==0 for a in nums)
    return [a//len(G) for a in nums]

def check_tags():
    # Equal-degree mixed radix tag and dual intersection.  For every
    # permutation, root readout is exactly Kronecker delta.
    count=0
    for n in range(1,9):
        k=(n-1).bit_length()
        code=[tuple((i>>j)&1 for j in range(k)) for i in range(n)]
        root=tuple(x for c in code for x in c)
        seen=set()
        for g in permutations(range(n)):
            a=tuple(x for i in inv(g) for x in code[i])
            assert sum(a)==sum(root)
            rootread=int(all(x<=y for x,y in zip(a,root)))
            assert rootread==int(g==identity(n))
            assert a not in seen
            seen.add(a)
            count+=1
    print('orthogonal binary colored tags',count,flush=True)

def check_standard_multiplicity():
    # Character of Sym^2 R from (chi(g)^2+chi(g^2))/2,
    # independently verify two trivial tensor-pair channels.
    chi=(2,0,-1)
    square=(2,2,-1)
    sym=tuple((a*a+b)//2 for a,b in zip(chi,square))
    assert sym==(3,1,0)
    assert sum(w*a*a for w,a in zip((1,3,2),sym))//6==2
    # det(U) is the same scalar on both invariant lines.
    print('double S3 standard determinant channel invariant multiplicity 2',flush=True)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--large',action='store_true')
    args=parser.parse_args()
    G=symmetric(3)
    d,blocks=check_group('S3',G)
    assert d==5
    for r in range(7):
        rank=check_s3_spectrum(r)
        assert rank==trace_hodge(G,blocks,r)
        print('S3 strict spectral dimension',5+r,'Hodge ranks',rank,flush=True)
    assert check_s3_spectrum()==[1,6,19,19,6,1]
    for name,G in [('D4',dihedral(4)),('D5',dihedral(5)),('A4',alternating(4)),
                   ('S4',symmetric(4)),('D7',dihedral(7)),('A5',alternating(5))]:
        check_group(name,G)
    if args.large: check_group('S5',symmetric(5))
    check_tags()
    check_standard_multiplicity()
    print('PASS: noncommuting coset cocycles, free affine actions, exact ternary spectrum and independent character ranks')

if __name__=='__main__': main()
