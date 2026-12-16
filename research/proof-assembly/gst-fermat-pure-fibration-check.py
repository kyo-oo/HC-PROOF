"""Finite search for matching actual constant-CM fibration source criteria.
The geometric sufficiency theorem is in the companion mathematical note.
This finite menu is neither a universal source proof nor a nonexistence theorem.
"""
import runpy
from pathlib import Path
from math import gcd
from itertools import permutations
from functools import lru_cache
from collections import defaultdict
m=runpy.run_path(str(Path(__file__).with_name('gst-fermat-surface-cm-source-check.py')));aux=m['aux']
@lru_cache(None)
def units(d):return [u for u in range(1,d) if gcd(u,d)==1]
@lru_cache(None)
def fibration_types(d,t):
 result={}
 for a,e,b,z in set(permutations(t)):
  c=gcd(e,d);r=d//c
  if r<=2 or gcd(a,c)>1:continue
  ep=e//c
  for beta in range(-8,9):
   if (a*beta+b)%c:continue
   gamma=(a*beta+b)//c
   L=min(0,1,beta);M=max(0,1,beta)
   w=[ep]*(M-L)+[x for x in ((gamma+ep*L)%r,(-gamma-ep*M)%r) if x]
   n=len(w)
   if n<=2:continue
   vals=[sum(u*x%r for x in w)//r for u in units(r)]
   if all(v in (1,n-1) for v in vals):
    typ=tuple(v==1 for v in vals)
    for g in range(3,r+1):
     if r%g:continue
     sub={};ok=True
     for u,v in zip(units(r),typ):
      key=u%g
      if key in sub and sub[key]!=v:ok=False;break
      sub[key]=v
     if ok:
      subtyp=tuple(sub[u] for u in units(g))
      result[g,subtyp]=(a,e,b,z,c,beta,gamma,tuple(w),r)
 return result

def search(p,q,k):
 d0,t0=aux['atom'](p,q);d=k*d0
 U=units(d);B=aux['dist_basis'](d);target=aux['mask'](d,tuple(k*a for a in t0))
 for pp,qq in [(2,3),(2,5),(2,7),(3,5),(3,7),(3,11),(3,13)]:
  dd,tt=aux['atom'](pp,qq)
  if d%dd==0:B.add(aux['mask'](d,tuple(d//dd*x for x in tt)),('K',(pp,qq)))
 if B.witness(target) is not None:return B.witness(target),0

 width=(4*d).bit_length();Uh=[u for u in U if 2*u<d]
 packed=[0]+[sum((a*u%d)<<(width*j) for j,u in enumerate(Uh)) for a in range(1,d)]
 E=[0]+[0 if 2*a==d else 1<<(min(a,d-a)-1) for a in range(1,d)]
 # First group by profile; consider only non-distribution collisions.
 groups=defaultdict(dict);n=0
 for t in m['tuples'](d):
  a,b,c,e=t;key=packed[a]+packed[b]+packed[c]+packed[e];z=E[a]^E[b]^E[c]^E[e]
  row=groups[key]
  if z in row:row[z].append(t)
  else:row[z]=[t]
 for row in groups.values():
  if len(row)<=1:continue
  keys=list(row)
  for i,z in enumerate(keys):
   for zz in keys[:i]:
    if B.witness(z^zz) is not None:continue
    for t in row[z]:
     f=fibration_types(d,t)
     if not f:continue
     for s in row[zz]:
      g=fibration_types(d,s)
      common=f.keys()&g.keys()
      if common:
       # Actual source, by matching pure weight-one family factors.
       n+=1
       hit=(t,s,[(r,f[r],g[r]) for r in common])
       B.add(z^zz,('F',hit))
       w=B.witness(target)
       if w is not None:return w,n
 return None,n
if __name__=='__main__':
 for p,q,ks in [(5,7,[1,2,3]),(2,11,[1,2,3,4]),(2,13,[1,2,3]),(3,17,[1,2,3]),(3,19,[1,2]),(5,11,[1,2,3]),(2,17,[1,2,3])]:
  for k in ks:
   w,n=search(p,q,k);print(p,q,k,'new matched pure-fibration pairs',n,'hit',[(a,b) for a,b in w if a=='F'] if w else None,flush=True)
   if w:break
