#!/usr/bin/env python3
"""Exact finite audit of native dual-flag incidence and cap sign formulas.
Uses boundary of an (N+1)-simplex. Checks combinatorial signs only.
Does not establish triangulability, comparison, or all Hodge directions.
"""
from itertools import combinations, permutations
from collections import Counter

def sign(seq):
    return (-1) ** sum(a > b for i,a in enumerate(seq) for b in seq[i+1:])

def clean(x):
    return {k:v for k,v in x.items() if v}

def boundary(chain):
    out=Counter()
    for f,c in chain.items():
        if len(f)>1:
            for i in range(len(f)):
                out[f[:i]+f[i+1:]] += c*(-1)**i
    return clean(out)

def flags(s, tail):
    out=[s]
    for t in tail:
        out.append(tuple(sorted(out[-1]+(t,))))
    return tuple(out)

def audit(N):
    V=tuple(range(N+2))
    top=[(tuple(v for v in V if v!=i),(-1)**i) for i in V]
    faces=[s for size in range(1,N+2) for s in combinations(V,size)]
    bank={}
    for s in faces:
        d=Counter()
        for t,e in top:
            if set(s).issubset(t):
                for p in permutations(v for v in t if v not in s):
                    d[flags(s,p)] += e*sign(s+p)
        bank[s]=clean(d)
    checked=0
    for s,d in bank.items():
        rhs=Counter();k=len(s)-1
        for a in V:
            if a not in s:
                t=tuple(sorted(s+(a,)))
                if t in bank:
                    c=(-1)**(k+1+t.index(a))
                    for f,v in bank[t].items():rhs[f]+=c*v
        assert boundary(d)==clean(rhs),(N,s)
        checked+=1
    # Coefficient-level literal cap identity, unique formal suffix as read.
    # Each term of the subdivided fundamental chain consists of a prefix
    # flag through s and suffix beginning at s.
    full=Counter()
    for t,e in top:
        for p in permutations(t):
            full[flags((p[0],),p[1:])] += e*sign(p)
    for k in range(N+1):
        lhs=Counter(); rhs=Counter()
        for f,c in full.items():
            lhs[(f[:k+1],f[k:])]+=c
        for s in faces:
            if len(s)!=k+1:continue
            for p in permutations(s):
                pref=flags((p[0],),p[1:])
                for suf,c in bank[s].items():rhs[(pref,suf)]+=sign(p)*c
        assert clean(lhs)==clean(rhs),(N,k)
    return checked,sum(len(x) for x in bank.values()),len(full)

if __name__=='__main__':
    for N in range(1,6):
        n,m,f=audit(N)
        print(f"N={N}: {n} faces; {m} dual flags; {f} top flags; boundary and all cap grades PASS")

# Literal single-simplex cap differential audit. A cochain is a
# deterministic arbitrary integer function of ordered suffix vertices.
def cap(s, r, beta):
    if len(s) <= r:
        return {}
    return {s[:len(s)-r]: beta(s[len(s)-r-1:])}

def add_scaled(out, c, scale=1):
    for f,v in c.items():out[f]+=scale*v

def cap_boundary_check(k,r):
    s=tuple(range(k+r+1))
    def beta(f):
        return sum((a+2)**(i+1) for i,a in enumerate(f)) - 13
    def delta(f):
        return sum((-1)**i*beta(f[:i]+f[i+1:]) for i in range(len(f)))
    lhs=Counter()
    for f,c in boundary({s:1}).items():add_scaled(lhs,cap(f,r,beta),c)
    add_scaled(lhs,boundary(cap(s,r,beta)),-1)
    rhs={f:(-1)**(k-1)*c for f,c in cap(s,r+1,delta).items()}
    assert clean(lhs)==clean(rhs),(k,r,clean(lhs),clean(rhs))

if __name__=='__main__':
    for k in range(1,7):
        for r in range(0,7):cap_boundary_check(k,r)
    print("Actual front/back cap differential coefficient check: all 42 (k,r) pairs PASS")
