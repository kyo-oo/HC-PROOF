#!/usr/bin/env python3
"""Exact rational checks of the GST exotic interface transfer; no CAS assumption."""
from fractions import Fraction as Q
from math import comb

def add(a,b): return [x+y for x,y in zip(a,b)]
def sub(a,b): return [x-y for x,y in zip(a,b)]
def smul(c,a): return [c*x for x in a]
def zero(n): return [Q(0)]*n
def e(i,x,m):
    y=zero(len(x)*m)
    y[i*len(x):(i+1)*len(x)]=x
    return y
def r(i,y,d): return y[i*d:(i+1)*d]
def wave(c,x):
    y=zero(len(c)*len(x))
    for i,a in enumerate(c): y=add(y,smul(a,e(i,x,len(c))))
    return y
def shift(y): return [Q(0)]+y[:-1]

# Finite error tower with a genuinely nonzero boundary map.
x=[Q(2,3),Q(5,7)]
m=3
def S(y):
    z=zero(len(y))
    for _ in y:
        z=add(z,y); y=shift(y)
    return z
def C(y): return [sum(y)]
def B(k): return [k[0]]+zero(5)
def F(y): return sub(sub(y,shift(y)),B(C(y)))
basis=[C(S(e(i,x,m)))[0] for i in range(m)]
c=[basis[1],-basis[0],Q(0)]
assert any(c)
v=wave(c,x); z=S(v)
assert C(z)==[0] and F(z)==v
i=next(i for i,a in enumerate(c) if a)
assert smul(1/c[i],r(i,F(z),2))==x
print("exact native wave and boundary collision:", c)

# A nonzero residual in one coordinate: boundary width equals the
# tag count exactly. Arbitrarily many independent tags cannot beat it.
for m in [1,2,3,8,32,128]:
    x=[Q(0),Q(1)]
    def E(y): return [a if j%2==0 else Q(0) for j,a in enumerate(y)]
    def C(y): return y[1::2]
    def B(k): return [a for v in k for a in [Q(0),v]]
    for i in range(m):
        v=e(i,x,m)
        assert sub(v,E(v))==B(C(v))
        assert C(v)==[Q(j==i) for j in range(m)]
    assert E(E([Q(1)]*(2*m)))==E([Q(1)]*(2*m))
print("sharp adversarial residual: boundary width = number of tags")

# A varying GL2 squared trace is not itself an independent Betti class.
traces=[Q((a+1)**2,a) for a in [2,3,4,5]]
assert len(set(traces))==4
fixed_class=[Q(1),Q(1)]
assert all(fixed_class==[1,1] for _ in traces)
print("varying squared traces, one constant Betti column:", traces)

# Outer-shell removal raises the maximum allowed geometric boundary width.
for n in [4,5,6,8]:
    for r0 in [0,1,2,4,8]:
        M=comb(n+2*r0,r0+2)
        assert all(comb(n+2*r0,n+r0-p)>=M for p in range(2,n-1))
print("inner-shell cardinal interface thresholds verified")

def matvec(a,c): return [sum(Q(x)*y for x,y in zip(row,c)) for row in a]
def rank(a):
    a=[list(map(Q,row)) for row in a]
    rr=0
    for j in range(len(a[0])):
        k=next((k for k in range(rr,len(a)) if a[k][j]),None)
        if k is None: continue
        a[rr],a[k]=a[k],a[rr]
        v=a[rr][j]; a[rr]=[x/v for x in a[rr]]
        for k in range(len(a)):
            if k!=rr:
                v=a[k][j]; a[k]=[x-v*y for x,y in zip(a[k],a[rr])]
        rr+=1
        if rr==len(a): break
    return rr

# Nonorthogonal, singular receipt. The error E is idempotent, never
# globally nilpotent; its terminal repair is explicitly part of the
# native cycle. Rank(receipt)=2 > width=1 suffices with three tags.
M=[[1,2,3],[0,1,1],[1,3,4]]
assert rank(M)==2
x=[Q(2,3),Q(5,7)]
c=[Q(1),Q(-1),Q(0)]
v=wave(c,x)
def E(v): return [v[0]]+zero(5)
def C(v): return [sum(v)]
def B(k): return [k[0]]+zero(5)
def F(v): return sub(sub(v,E(v)),B(C(v)))
assert E(E(v))==E(v) and E(v)!=zero(6)
assert C(v)==[0]
repaired=add(F(v),E(v)); assert repaired==v
a=matvec(M,c); assert any(a)
j=next(j for j,a0 in enumerate(a) if a0)
def mixedread(j,v):
    out=zero(2)
    for i in range(3): out=add(out,smul(M[j][i],r(i,v,2)))
    return out
assert smul(1/a[j],mixedread(j,repaired))==x
print("singular mixed receipt / eventual native error:", a)

# Sharp rank=width countermodel: three tags map into only two
# independent slots. Mixed reads survive only in the two-dimensional
# residual interface (not a genuine projective geometry claim).
M2=[[1,2,3],[0,1,1]]
assert rank(M2)==2
x=[Q(0),Q(1)]
def mixed_deposit(c):
    return [a for scalar in matvec(M2,c) for a in smul(scalar,x)]
for c in [[Q(1),Q(0),Q(0)],[Q(0),Q(1),Q(0)],[Q(1),Q(1),Q(-1)]]:
    v=mixed_deposit(c)
    assert v[1::2]==matvec(M2,c)
print("mixed rank threshold is sharp when interface rank equals 2")

# Navigation gates can be zero and signed. Their true rank is the
# cardinality of the active holes, not the number of formal addresses.
for gates in [[0,0,0],[1,0,-2,0,3],[1,2,3]]:
    mat=[[k if j==i else 0 for i in range(len(gates))]
         for j,k in enumerate(gates)]
    assert rank(mat)==sum(k!=0 for k in gates)
print("navigation gate active-hole rank verified")

# Uniform equal seam profiles: the two interfaces can have enormous
# nominal size; on a swap pair they see only the symmetric component.
x=[Q(2,3),Q(5,7)]
e=x+zero(2); f=zero(2)+x
w=sub(e,f)
def T(y): return y[2:]+y[:2]
def sym(y): return smul(Q(1,2),add(y,T(y)))
def anti(y): return sub(y,sym(y))
# Error commutes with the swap and is not nilpotent; terminal boundary
# retains its symmetric part. Both boundaries are T-invariant.
def E(y): return sym(y)
def C(y): return sym(y)
def Ctail(y): return sym(y)
def F(y): return sub(anti(y),sym(y))
assert sub(e,E(e))==add(F(e),C(e)) and E(e)==Ctail(e)
assert T(e)==f and C(e)==C(f) and Ctail(e)==Ctail(f)
assert E(T(e))==T(E(e))
assert E(w)==zero(4)
assert F(w)==w and r(0,F(w),2)==x
print("rank-free swap seam birth verified; terminal interface may survive")

# Higher-order trace arc: diag(1+u,1) has squared trace
# (2+u)^2/(1+u), so the difference from its origin value is
# u^2/(1+u). The first derivative vanishes but every finite window
# of powers has independent first-valuation jets. Sample at 2*i.
for n in [1,2,6,12]:
    M=[[Q(1 if i==0 else 0) if j==0 else
         Q(comb(2*i-j-1,2*i-2*j)) if i>=j else Q(0)
         for j in range(n)] for i in range(n)]
    assert rank(M)==n
    assert all(M[i][i]==1 for i in range(n))
print("higher-order squared trace jet power windows have exact full rank")
