"""Exact sign-cone coverage for the Fermat balanced-triple criterion.
Requires SymPy. Each positive result covers every tuple length, not a sample.
"""
import argparse
from itertools import combinations,product
from math import gcd,lcm
from sympy import Matrix
from functools import reduce

def primitive(v):
 den=lcm(*(x.q for x in v))
 vals=[int(x*den) for x in v]
 g=reduce(gcd,vals)
 return tuple(x//g for x in vals)

def test(d):
 a=list(range(1,(d+1)//2)); us=[x for x in range(1,d) if gcd(x,d)==1]
 B=Matrix([[2*(x*y%d)-d for y in a] for x in us if x<d/2])
 K=Matrix.hstack(*B.nullspace())
 if d==12: K=K*Matrix([[2,1,0],[0,1,0],[0,0,1]])
 if d==18: K=K*Matrix([[1,0,0,0,0],[0,1,0,0,0],[1,1,-2,-1,0],[0,0,0,1,0],[0,0,0,0,1]])
 # Check lattice saturation via gcd of maximal minors = 1.
 r=K.cols
 assert B*K == Matrix.zeros(B.rows,r)
 assert K.rank()==r==B.cols-B.rank()
 assert all(x.q==1 for x in K)
 assert reduce(gcd,(int(K[list(I),:].det()) for I in combinations(range(K.rows),r)))==1
 R=set()
 for I in combinations(range(K.rows),r-1):
  M=K[list(I),:]
  if M.rank()!=r-1:continue
  w=primitive(M.nullspace()[0]);R.add(w);R.add(tuple(-x for x in w))
 im={w:tuple(map(int,K*Matrix(w))) for w in R}
 def compatible(v,s):return all(x*t>=0 for x,t in zip(v,s))
 def pattern(v):
  return tuple(x for i,c in enumerate(v,1) for x in [i if c>0 else d-i]*abs(c))
 def good(v):
  p=pattern(v)
  return any(all(d<sum((u*x)%d for x in t)<2*d for u in us) for t in combinations(p,3))
 gen=set(im.values()); bases=0; maxdet=0
 for s in product([-1,1],repeat=K.rows):
  rays=sorted(w for w in R if compatible(im[w],s))
  for ws in combinations(rays,r):
   A=Matrix.hstack(*(Matrix(w) for w in ws));det=abs(int(A.det()))
   if not det:continue
   bases+=1;maxdet=max(maxdet,det)
   if det==1:continue
   inv=A.inv()
   bounds=[(sum(min(0,w[i]) for w in ws),sum(max(0,w[i]) for w in ws)) for i in range(r)]
   pts=[]
   for z in product(*(range(lo,hi+1) for lo,hi in bounds)):
    c=inv*Matrix(z)
    if all(0<=x<1 for x in c):
     pts.append(z)
     if any(z):gen.add(tuple(map(int,K*Matrix(z))))
   assert len(pts)==det,(d,ws,len(pts),det)
 bad=sorted([v for v in gen if not good(v)],key=lambda v:(sum(map(abs,v)),v))
 print(d,"K",K.tolist(),"rays",len(R),"bases",bases,"maxdet",maxdet,"generators",len(gen),"bad",len(bad), "minbad",[(v,pattern(v)) for v in bad[:3]],flush=True)
 return K,gen,bad
if __name__ == "__main__":
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument("degrees",type=int,nargs="*",default=[12,14,15,16,18,20,21,22,25,27])
 args=parser.parse_args()
 for d in args.degrees:
  if d not in [12,14,15,16,18,20,21,22,25,27]:
   parser.error("this certificate supplies a saturated integral basis only for the listed degrees")
  test(d)
