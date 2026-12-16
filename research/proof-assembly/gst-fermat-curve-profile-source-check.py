"""Exact Hodge-divisor source test on products of Fermat curves.
The companion note proves the actual geometric concatenation return.
Run with no arguments to replay the extended two-prime search.
"""
import runpy
from pathlib import Path
from math import gcd
from itertools import combinations
m=runpy.run_path(str(Path(__file__).with_name('gst-fermat-surface-cm-source-check.py')));aux=m['aux']
def curve_lift(p,q,k,limit=0):
 d0,t0=aux['atom'](p,q);d=d0*k;t0=tuple(k*a for a in t0)
 U=[u for u in range(1,d) if 2*u<d and gcd(u,d)==1];width=(3*d).bit_length()
 packed=[0]+[sum((a*u%d)<<(width*j) for j,u in enumerate(U)) for a in range(1,d)]
 E=[0]+[0 if 2*a==d else 1<<(min(a,d-a)-1) for a in range(1,d)]
 B=aux['dist_basis'](d);target=aux['mask'](d,t0);seen={}
 if B.witness(target) is not None:return B.witness(target)
 for a in range(1,d):
  for b in range(a,d):
   c=(-a-b)%d
   if c<b:continue
   t=(a,b,c);key=packed[a]+packed[b]+packed[c];v=E[a]^E[b]^E[c]
   old=seen.get(key)
   if old is None:seen[key]=(t,v);continue
   tt,oldmask=old;z=v^oldmask
   if not z:continue
   if B.witness(z) is None:
    g=t+tuple(d-a for a in tt);assert aux['hodge'](d,g)
    B.add(z,('C',(t,tt)))
    w=B.witness(target)
    if w is not None:
     return w
 return None
if __name__=='__main__':
 for p,q in combinations(aux['primes'](35),2):
  d0,_=aux['atom'](p,q)
  if d0>300:continue
  for k in (1,2,3,4,5,6,7,8,9,10,12,15,18,24,30):
   if k*d0>1200:continue
   w=curve_lift(p,q,k)
   if w is not None:
    print('ACTUAL CURVE SOURCE',p,q,k*d0,[(a,b) for a,b in w if a=='C'],flush=True);break
  else:print('none',p,q,flush=True)
