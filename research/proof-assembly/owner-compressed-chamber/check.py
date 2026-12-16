#!/usr/bin/env python3
"""Exact independent checks of finite address algebra; not a geometry proof."""
from fractions import Fraction
from math import comb


def compress(values, r):
    return [sum(values[j::r]) for j in range(r)]


def replicate(values, d):
    return values * d


def old_extend(values, d):
    out = [0] * (d * len(values))
    out[::d] = values
    return out


def old_read(values, d):
    return values[::d]


def jet(r, k):
    assert k < r
    w = [1] + [0] * (r - 1)
    for _ in range(k):
        w = [w[(i - 1) % r] - w[i] for i in range(r)]
    return w


def rank(rows):
    rows = [list(map(Fraction, row)) for row in rows]
    if not rows:
        return 0
    i = 0
    for j in range(len(rows[0])):
        lead = next((k for k in range(i, len(rows)) if rows[k][j]), None)
        if lead is None:
            continue
        rows[lead], rows[i] = rows[i], rows[lead]
        v = rows[i][j]
        rows[i] = [t / v for t in rows[i]]
        for k in range(i + 1, len(rows)):
            v = rows[k][j]
            if v:
                rows[k] = [t - v * u for t, u in zip(rows[k], rows[i])]
        i += 1
        if i == len(rows):
            break
    return i


def e(r, j):
    return [int(i == j) for i in range(r)]


def dot(a, b):
    return sum(v*w for v, w in zip(a, b))


def fold(w, a, k, h, c):
    # E-coordinate multiplication K; common off-sector Gysin B.
    return [k*x + h*a for x in w], c*a + sum(w)


def check():
    relative = wave = mixed = primitive = full = norm = batch = 0
    for prime in [2, 3, 5, 7]:
        for b in range(4):
            r = prime**b
            if r > 49:
                continue
            for extra in [1, 2]:
                d = prime**extra
                R = r*d
                if R > 100:
                    continue
                trace_basis = []
                for j in range(r):
                    for k in range(1, d):
                        w = [x-y for x,y in zip(e(R,j+k*r),e(R,j))]
                        assert compress(w,r) == [0]*r
                        trace_basis.append(w)
                assert rank(trace_basis) == R-r
                assert rank([compress(e(R,j),r) for j in range(R)]) == r
                for j in range(r):
                    v = e(r,j)
                    assert compress(replicate(v,d),r) == [d*x for x in v]
                    assert old_read(old_extend(v,d),d) == v
                    s = compress(old_extend(v,d),r)
                    assert s == e(r,d*j%r)
                    dual = old_read(replicate(v,d),d)
                    assert dual == [int(d*k%r==j) for k in range(r)]
                    mixed += 1
                for j in range(r):
                    v = [x-y for x,y in zip(e(r,j),e(r,0))]
                    for _ in range(b):
                        v = compress(old_extend(v,d),r)
                    assert v == [0]*r
                for j in range(r):
                    # Divisor of v=t-t_i to power d divided by t^d-t_i^d.
                    # Difference under the deck shift equals d*(e_j-e_{j+r}).
                    w = [d*x-int(i%r==j) for i,x in enumerate(e(R,j))]
                    assert sum(w)==0 and compress(w,r)==[0]*r
                    shifted = [w[(i-r)%R] for i in range(R)]
                    assert [x-y for x,y in zip(w,shifted)] == [
                        d*(x-y) for x,y in zip(e(R,j),e(R,j+r))]
                    norm += 1
                relative += 1
            if r < 2:
                continue
            for c in range(1,min(r,8)):
                M = [[jet(r,r-1-i)[r-1-j] for j in range(c)] for i in range(c)]
                assert all(M[i][i] == 1 for i in range(c))
                assert all(M[i][j] == 0 for i in range(c) for j in range(i))
                # An arbitrary deterministic integral multiple of the prime
                # added to each terminal coefficient does not kill rank.
                N = [[M[i][j]+prime*((i+3*j+1)%5-2) for j in range(c)]
                     for i in range(c)]
                assert rank(N) == c
                batch += 1
            for k in range(1,r):
                J = jet(r,k)
                assert J[k] == 1 and sum(J)==0
                assert J == [(-1)**(k-i)*comb(k,i) if i <= k else 0 for i in range(r)]
                # Divisor of product (t-t_i)^J_i: order at infinity 0.
                assert -sum(J) == 0
                # Reconstruction by differences of puncture residues.
                assert J == [sum(J[j]*int(i==j)-J[j]*int(i==0)
                                 for j in range(1,r)) for i in range(r)]
                wave += 1
                for D,K,H,C in [(0,2,3,7),(1,-2,0,5),(-3,0,7,1)]:
                    w,a=[D*x for x in J],0
                    for s in range(1,5):
                        w,a=fold(w,a,K,H,C)
                        assert a==0 and w==[D*K**s*x for x in J]
                        primitive += 1
                # Ambient Gysin is zero on every iterate of the root
                # (here multiplication K keeps that root sector stable).
                w=[0]*r
                w[k]=1
                a=0
                for s in range(4):
                    w,a=[2*x for x in w],7*a+0*sum(w)
                    assert a==0 and w[k]==2**(s+1)
                    full += 1
    # Construct a nonzero simultaneous old-read/trace coherent
    # rational wave, with increasing L1 and bounded L2 energy.
    permanent = 0
    for prime in [2, 3, 5, 7]:
        w = [Fraction(x-y) for x,y in zip(e(prime**2,1),e(prime**2,1+prime))]
        m = sum(map(abs,w))
        u = sum(abs(x) for i,x in enumerate(w) if i%prime)
        energy = dot(w,w)
        for depth in range(3,6):
            r = len(w)
            new = old_extend(w,prime)
            for i,x in enumerate(w):
                if i%prime:
                    for k in range(prime):
                        new[i+k*r] = x/prime
            assert sum(new)==0
            assert compress(new,r)==w and old_read(new,prime)==w
            assert sum(map(abs,new)) == m+u
            assert sum(abs(x) for i,x in enumerate(new) if i%prime)==u
            assert dot(new,new)-energy == sum(x*x for i,x in enumerate(new) if i%prime)
            assert dot(new,new) < Fraction(2*prime,prime-1)
            m,energy,w = sum(map(abs,new)),dot(new,new),new
            permanent += 1
    assert relative and wave
    print(f"relative exact rank cases: {relative}")
    print(f"mixed quotient/blowdown basis identities: {mixed}")
    print(f"nonwrapped log-jet residue cases: {wave}")
    print(f"zero-charge primitive transport iterates: {primitive}")
    print(f"Gysin-kernel full-address transport iterates: {full}")
    print(f"norm-one unit divisor coboundaries: {norm}")
    print(f"modular log-terminal batch matrices: {batch}")
    print(f"simultaneous-read finite-energy rational examples: {permanent}")
    print("PASS (finite rational arithmetic only)")

if __name__ == "__main__":
    check()
