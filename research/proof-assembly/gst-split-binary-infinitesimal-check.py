"""Independent finite checks of the actual Jacobian first-derivative test.
Analytic/geometry proof in gst-split-binary-infinitesimal-source.md.
"""
from itertools import product
from math import gcd, comb


def units(d):return [u for u in range(1,d) if gcd(u,d)==1]


def expected(d,n):
    if d not in (3,4,6):return (d-1)**n
    return sum(comb(n,2*r)*comb(2*r,r)*(d-1)**(n-2*r)*(d-2)**(2*r) for r in range(n//2+1))


def pairs(d):
    # Independent first-derivative criterion over every rational embedding.
    U=units(d)
    keep=[]
    for a,b in product(range(1,d),repeat=2):
        invisible=True
        for u in U:
            aa=u*a%d;bb=u*b%d
            for k in range(0,d):
                # Direct multiplication of actual Jacobian monomial by G.
                if (aa-1+d-k<=d-2 and bb-1+k<=d-2):
                    invisible=False;break
            if not invisible:break
        predicted=(a+b==d or d in (3,4,6) and a+b in (d-1,d+1))
        assert invisible==predicted,(d,a,b)
        if invisible:keep.append((a,b))
    return keep


def enumerate_tuples(d,n):
    U=units(d); keep=set(pairs(d)); total=0;visible=0;invisible=0
    for t in product(range(1,d),repeat=2*n):
        if sum(t)!=d*n:continue
        if not all(sum(u*a%d for a in t)==d*n for u in U):continue
        total+=1
        if all((t[2*j],t[2*j+1]) in keep for j in range(n)):invisible+=1
        else:visible+=1
    assert invisible==expected(d,n)
    return total,invisible,visible


def count(d,n,keep):
    h={0:1}
    for _ in range(n):
        b={}
        for s,c in h.items():
            for x,y in keep:b[s+x+y]=b.get(s+x+y,0)+c
        h=b
    return h.get(d*n,0)


def actual_binary_ring(d, roots):
    # Exact rational quotient for a genuinely non-Fermat binary form.
    from sympy import symbols, prod, groebner, Poly, Matrix, QQ
    x,y=symbols('x y')
    F=prod(y-a*x for a in roots).expand()
    G=groebner([F.diff(x),F.diff(y)],x,y,domain=QQ,order='grlex')
    T=2*d-4
    LM=[f.LM(order=G.order).exponents for f in G.polys]
    def mon(s):
        if s<0:return []
        return [(i,s-i) for i in range(s+1) if not any(i>=a and s-i>=b for a,b in LM)]
    def mult(a,b):
        return Poly(G.reduce(x**(a[0]+b[0])*y**(a[1]+b[1]))[1],x,y,domain=QQ).as_dict()
    assert len(mon(T))==1 and not mon(T+1)
    top=mon(T)[0]
    for s in range(T+1):
        A=mon(s); B=mon(T-s)
        assert len(A)==min(s+1,T-s+1)
        pairing=Matrix([[mult(a,b).get(top,0) for b in B] for a in A])
        assert pairing.rank()==len(A)==len(B)
        # Stack all actual degree-d maps into the next graded piece.
        C=mon(d);D=mon(s+d)
        if not C or not D:
            assert s>=d-3
        else:
            rows=[]
            for b in C:
                v=[mult(a,b) for a in A]
                rows.extend([[r.get(out,0) for r in v] for out in D])
            assert Matrix(rows).rank()==(len(A) if s<=d-4 else 0)



if __name__=='__main__':
    for d,n in [(3,3),(4,3),(5,3),(6,3),(7,3),(8,3),(9,3),(10,3),(11,3),(3,6),(4,5),(5,4),(6,4)]:
        print('degree, blocks, (rational Hodge orbit dimension, invisible, visible)',d,n,enumerate_tuples(d,n),flush=True)
    for d in range(2,61):
        keep=pairs(d)
        for n in range(2,15):assert count(d,n,keep)==expected(d,n)
    print('pairwise exact verification for d=2..60, block counts 2..14',flush=True)
    for d in range(3,11):
        for roots in [list(range(1,d+1)),[i*i+1 for i in range(d)]]:
            actual_binary_ring(d,roots)
        print('two exact non-Fermat binary rings at degree',d,flush=True)
