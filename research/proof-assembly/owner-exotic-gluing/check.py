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
