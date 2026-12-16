"""Exact Newton/Vandermonde residue coefficient checks, not universal Hodge proof."""
from sympy import symbols, Poly, Matrix, expand, prod, diff
from math import factorial, gcd
from importlib.machinery import SourceFileLoader
from pathlib import Path

HERE = Path(__file__).parent
mod = SourceFileLoader('aux',str(HERE/'gst-fermat-torsion-auxiliary-lift.py')).load_module()

def newton(p):
    e=symbols('e1:'+str(p+1)); P=[None]+[0]*p
    for n in range(1,p+1):
        P[n]=expand(sum((-1)**(i-1)*e[i-1]*P[n-i] for i in range(1,n)) + (-1)**(n-1)*n*e[n-1])
    k=(p-1)//2; G=[0]*k
    for mon,coef in Poly(P[p]-p*e[-1],*e).terms():
        if not coef:continue
        i=next(i for i in range(k) if mon[i])
        G[i]+=coef*prod(v**(a-(i==j)) for j,(v,a) in enumerate(zip(e,mon)))
    assert expand(P[p]-p*e[-1]-sum(e[i]*G[i] for i in range(k)))==0
    rows=list(e[:k])+G+[e[-1]]
    J=Matrix([[diff(f,x).subs(dict.fromkeys(e,0)) for x in e] for f in rows])
    assert abs(J.det())==p**k
    return e,G,J.det()

def direct(p,c):
    e,G,_=newton(p); k=(p-1)//2; x=symbols('x0:'+str(p+1)); y=[v**c for v in x[:-1]]
    from itertools import combinations
    subst={e[i-1]:sum(prod(a) for a in combinations(y,i)) for i in range(1,p+1)}
    # Gamma^c=-p is only used in F=sum f_i g_i. For the coefficient,
    # symbolic gamma=1 suffices because it is linear in gamma.
    f=[subst[v] for v in e[:k]]; g=[expand(v.subs(subst,simultaneous=True)) for v in G]
    q=prod(x[:-1]); z=x[-1]**p
    pair=[z-q,sum(z**(c-1-i)*q**i for i in range(c))]
    J=Matrix([[diff(v,w) for w in x] for v in f+g+pair])
    # Extract the z^(c-2) term in the last two rows' wedge, then
    # verify complete p-variable minor for p=3 or 5.
    rows=Matrix([[diff(v,w) for w in x[:-1]] for v in f+g+[q]])
    det=Poly(rows.det(method='domain-ge'),*x[:-1])
    coef=det.coeff_monomial(prod(x[j]**(c*j) for j in range(p)))
    assert abs(coef)==c**(p-1)*p**k
    # Final d f ^ d g includes -pc at x_p^(pc-p-1).
    assert abs(-p*c*coef)==c**p*p**(k+1)
    print('direct minor',p,c,'coefficient',abs(-p*c*coef),flush=True)

for p in [3,5,7,11,13,17]:
    _,_,v=newton(p); print('Newton determinant',p,v,flush=True)
for p,c in [(3,2),(3,3),(5,2),(5,3)]:direct(p,c)

# All distribution plus pair-atom parity rank in three-prime cases.
for d in [30,60,84,90,105,120,126,140,150,180,210,231,234,330,390,630,900]:
    B=mod.dist_basis(d); old=len(B.B); k=(d-1)//2-sum(gcd(i,d)==1 for i in range(1,d))//2
    ps=mod.pfactors(d)
    for i,p in enumerate(ps):
        for q in ps[i+1:]:
            d0,t=mod.atom(p,q)
            if d%d0==0:
                t=tuple(a*(d//d0) for a in t); assert mod.hodge(d,t)
                B.add(mod.mask(d,t),('P',t))
    assert len(B.B)==k
    print('pair-atom parity',d,k-old,'full',flush=True)
