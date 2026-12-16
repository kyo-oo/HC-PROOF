"""Search for a short representative of the new top even-support atom.
MILP is only a search aid; each returned tuple is independently checked
by exact rational Hodge sums and exact GF(2) distribution quotient.
No optimality claim is used in any geometric theorem.
"""
import importlib.util,pathlib,sys
from itertools import combinations
from math import gcd,prod
from sympy import factorint
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
sp=importlib.util.spec_from_file_location('atoms',pathlib.Path(__file__).with_name('gst-fermat-even-support-atoms.py'));a=importlib.util.module_from_spec(sp);sp.loader.exec_module(a);aux=a.aux

def topfunc(d):
    ms=[p**k for p,k in factorint(d).items() if p**k>2];r=len(ms);assert r%2==0
    B=aux.dist_basis(d)
    for s in range(2,r,2):
        for T in combinations(range(r),s):
            d0,t=a.atom([ms[i] for i in T]);B.add(aux.mask(d,tuple(d//d0*x for x in t)),('A',t))
    dd,t=a.atom(ms);assert dd==d or d==2*dd;t=tuple(d//dd*x for x in t)
    def reduce(v):
        for i,(b,w) in sorted(B.B.items(),reverse=True):
            if v>>i&1:v^=b
        return v
    z=reduce(aux.mask(d,t));assert z
    bit=z.bit_length()-1
    func=[(reduce(1<<i)>>bit)&1 for i in range((d-1)//2)]
    assert all(sum(func[i] for i in range(len(func)) if b>>i&1)%2==0 for b,_ in B.B.values())
    assert sum(func[i] for i in range(len(func)) if aux.mask(d,t)>>i&1)%2==1
    return func,t,B

def search(d,seconds):
    func,t0,B=topfunc(d);m=len(func);u=[u for u in range(1,d//2+1) if gcd(u,d)==1]
    F=np.array([[2*(u*a%d)-d for a in range(1,m+1)] for u in u],np.int64)
    # x=(positive counts,negative counts,parity slack,optional central count,evenness slack)
    # Hodge equations use integer coefficients; central d/2 has zero centered vector.
    ell=np.array(func,dtype=np.int64);n=2*m+3
    A=np.zeros((len(F)+2,n),np.float64);A[:-2,:m]=F;A[:-2,m:2*m]=-F
    A[-2,:m]=ell;A[-2,m:2*m]=-ell;A[-2,2*m]=-2
    A[-1,:2*m]=1;A[-1,2*m+1]=1;A[-1,2*m+2]=-2
    target=np.zeros(len(F)+2);target[-2]=1
    c=np.ones(n);c[2*m]=c[2*m+2]=0
    L=len(t0);low=np.zeros(n);high=np.full(n,L,dtype=float);low[2*m]=-L;high[2*m+1]=int(d%2==0)
    # Known tuple gives finite upper objective. Ask strictly shorter.
    C=LinearConstraint(A,target,target)
    print('search degree',d,'known length',L,'variables',n,flush=True)
    res=milp(c,integrality=np.ones(n),bounds=Bounds(low,high),constraints=[C,LinearConstraint(c,0,L-1)],options={'time_limit':seconds,'mip_rel_gap':0.0})
    print('status',res.status,res.message,flush=True)
    if res.x is None:return None
    x=np.rint(res.x).astype(np.int64);assert np.array_equal(A@x,target)
    t=[]
    for i in range(m):
        v=int(x[i]-x[m+i]);t += [i+1 if v>0 else d-i-1]*abs(v)
    if len(t)%2:t.append(d//2)
    assert aux.hodge(d,t) and B.witness(aux.mask(d,t)) is None
    print('EXACT VALID ATOM',d,len(t),tuple(t),flush=True);return tuple(t)

SHORT_420=(8,392,384,332,89,99,103,283,269,152,171,223,219,217,209,210)

def verify_fixed():
    ell,t0,B=topfunc(420)
    assert len(SHORT_420)==16 and aux.hodge(420,SHORT_420)
    assert B.witness(aux.mask(420,SHORT_420)) is None
    print('PASS: degree-420 length-16 top atom',SHORT_420,flush=True)

if __name__=='__main__':
    verify_fixed()
    if len(sys.argv)>1:search(int(sys.argv[1]),float(sys.argv[2]) if len(sys.argv)>2 else 60)
