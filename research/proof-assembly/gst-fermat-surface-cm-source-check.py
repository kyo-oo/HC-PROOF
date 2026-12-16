"""Exact surface profile collisions for two-prime Fermat atoms.

A pair t,u of surface characters with equal full Hodge profile and
different distribution parity produces the atom t+(-u).
All packed profile coordinates are exact; there are no approximate
rank or hash comparisons. See the companion note for geometric return.
"""
from itertools import combinations
from math import gcd
from pathlib import Path
import runpy,argparse
from collections import Counter

aux=runpy.run_path(str(Path(__file__).with_name('gst-fermat-torsion-auxiliary-lift.py')))

def setup(p,q,k=1):
    d0,t0=aux['atom'](p,q)
    d=d0*k;t=tuple(k*a for a in t0)
    assert len([v for v in aux['pfactors'](d) if v!=2 or d%4==0])==2
    assert aux['hodge'](d,t)
    B=aux['dist_basis'](d)
    def reduce(v):
        for j,(w,_) in sorted(B.B.items(),reverse=True):
            if (v>>j)&1:v^=w
        return v
    z=reduce(aux['mask'](d,t));assert z
    bit=z.bit_length()-1
    ell=[(reduce(1<<i)>>bit)&1 for i in range((d-1)//2)]
    for w,_ in B.B.values():
        assert sum(ell[i] for i in range(len(ell)) if w>>i&1)%2==0
    E=[0]+[ell[min(i,d-i)-1] if 2*i!=d else 0 for i in range(1,d)]
    def parity(t):return sum(E[i] for i in t)%2
    assert parity(t)==1
    return d,t,E,parity

def tuples(d):
    for a in range(1,d):
        for b in range(a,d):
            for k in (1,2,3):
                s=k*d-a-b
                cmin=max(b,s-d+1)
                cmax=min(d-1,s//2)
                for c in range(cmin,cmax+1):
                    yield a,b,c,s-c

def profile(u,d,t):
    return tuple(sum(i*v%d for i in t)//d-2 for v in u)

def search(p,q, exhaustive=False,k=1):
    d,t0,E,parity=setup(p,q,k)
    U=[u for u in range(1,d) if gcd(u,d)==1]
    Uhalf=[u for u in U if 2*u<d]
    width=(4*d).bit_length()
    packed=[0]+[sum((a*u%d)<<(width*j) for j,u in enumerate(Uhalf)) for a in range(1,d)]
    # One initial representative and exact counts per parity suffice.
    seen={};best=None;N=0;hits=Counter()
    # Stabilizers used only after parity collisions.
    Uidx={u:i for i,u in enumerate(U)}
    for t in tuples(d):
        N+=1
        a,b,c,e=t
        k=packed[a]+packed[b]+packed[c]+packed[e]
        z=E[a]^E[b]^E[c]^E[e]
        row=seen.get(k)
        if row is None:
            seen[k]=[t,None,1,0] if z==0 else [None,t,0,1]
            continue
        v=row[1-z]
        if v is not None:
            f=profile(U,d,t);assert f==profile(U,d,v)
            assert parity(t)!=parity(v)
            g=t+tuple(d-i for i in v)
            assert aux['hodge'](d,g) and parity(g)==1
            h=f.count(-1)
            s=sum(all(f[Uidx[u*w%d]]==f[i] for i,u in enumerate(U)) for w in U)
            assert h%s==0
            hits[h,s]+=row[3-z]
            cost=(h//s,len(U)//s,h,t,v)
            if best is None or cost<best:best=cost
            if not exhaustive and h==0:
                return d,N,best,hits
        if row[z] is None:row[z]=t
        row[2+z]+=1
    return d,N,best,hits

def multi_lift(p,q,k):
 d0,t0=aux['atom'](p,q);d=d0*k;t0=tuple(k*a for a in t0)
 Uhalf=[u for u in range(1,d) if 2*u<d and gcd(u,d)==1];width=(4*d).bit_length()
 packed=[0]+[sum((a*u%d)<<(width*j) for j,u in enumerate(Uhalf)) for a in range(1,d)]
 E=[0]+[0 if 2*a==d else 1<<(min(a,d-a)-1) for a in range(1,d)]
 B=aux['dist_basis'](d);target=aux['mask'](d,t0);seen={}
 w=B.witness(target)
 if w is not None:return w
 for t in tuples(d):
  a,b,c,e=t;key=packed[a]+packed[b]+packed[c]+packed[e]
  v=E[a]^E[b]^E[c]^E[e]
  old=seen.get(key)
  if old is None:seen[key]=(t,v);continue
  tt,oldmask=old;z=v^oldmask
  if not z:continue
  # reduce exact, avoid computing Hodge checks unless new independent source.
  if B.witness(z) is None:
   assert profile(Uhalf,d,t)==profile(Uhalf,d,tt)
   g=t+tuple(d-a for a in tt);assert aux['hodge'](d,g)
   B.add(z,('P',(t,tt)))
   w=B.witness(target)
   if w is not None:
    return w
 return None

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--limit',type=int,default=100)
    parser.add_argument('--all',action='store_true')
    parser.add_argument('--scale',type=int,default=1)
    parser.add_argument('--multi',action='store_true')
    args=parser.parse_args()
    if args.multi:
        unresolved=[(2,17),(2,19),(2,23),(2,29),(2,31),
          (3,23),(3,29),(3,31),(5,13),(5,17),(5,19),(5,23),(5,29),
          (7,11),(7,13),(7,17),(7,19),(11,13)]
        for p,q in unresolved:
            d0,_=aux['atom'](p,q)
            for k in (3,4,5,6,7,8,9,10):
                if k*d0>360:continue
                w=multi_lift(p,q,k)
                print(p,q,k*d0,'match',[(a,b) for a,b in w if a=='P'] if w else None,flush=True)
                if w:break
    elif not args.all:
        d,N,best,hits=search(5,7,True)
        assert d==35
        print('degree 35',N,'surface tuples; collision counts',dict(hits),'best',best,flush=True)
        assert sum(hits.values())==72 and hits[1,1]==48 and hits[2,1]==24
        assert best[:3]==(1,24,1)
        # Fixed witness selected separately from the optimization order.
        p,q=(1,8,28,33),(9,17,20,24)
        U=[u for u in range(1,d) if gcd(u,d)==1]
        _,_,_,parity=setup(5,7)
        assert profile(U,d,p)==profile(U,d,q)
        assert parity(p)!=parity(q)
        t=p+tuple(d-i for i in q)
        assert aux['hodge'](d,t) and parity(t)==1
        print('fixed K3-type profiles',p,q,profile(U,d,p),'atom',t,flush=True)
        for pp,qq,k,t,s in [
            (2,11,1,(1,22,24,41),(7,11,31,39)),
            (2,13,1,(2,3,7,40),(1,5,9,37)),
            (3,17,2,(3,11,34,54),(1,7,13,81)),
            (3,19,2,(2,11,42,59),(1,13,14,86)),
            (5,11,2,(1,23,93,103),(1,4,107,108)),
            (2,17,3,(11,23,31,139),(5,29,61,109)),
        ]:
            d0,a0=aux['atom'](pp,qq);d=k*d0
            U=[u for u in range(1,d) if gcd(u,d)==1]
            f=profile(U,d,t);assert f==profile(U,d,s)
            g=t+tuple(d-i for i in s);assert aux['hodge'](d,g)
            B=aux['dist_basis'](d)
            delta=aux['mask'](d,g)^aux['mask'](d,tuple(k*a for a in a0))
            # Exact parity criterion: the difference of the Hodge kernel
            # vectors belongs to R_d. In particular the new 3-prime
            # auxiliary conductor 204 has NO other torsion bit.
            w=B.witness(delta);assert w is not None
            stab=[v for v in U if all(f[U.index(u*v%d)]==f[i] for i,u in enumerate(U))]
            print('PASS target atom',d0,'via',d,t,s,'profile counts',
                (f.count(-1),f.count(0),f.count(1)),'stabilizer',stab,
                'correction distributions',len(w),flush=True)

    else:
        for p,q in combinations(aux['primes'](35),2):
            d0=(4 if p==2 else p)*q
            if d0>args.limit:continue
            d,N,best,hits=search(p,q,k=args.scale)
            print('degree',d,'primes',p,q,'tested',N,'best',best,'hits',dict(hits),flush=True)
