"""Exact independent sheet enumeration and the projective quadric chart."""
from itertools import product,combinations
from fractions import Fraction as Q
from math import prod
def signs(i):return (-1 if i else 1)
def shifts(p,q,tags):
 # Enumerate actual interior sheets. Never use an endpoint coefficient formula here.
 labels=list(product(range(q),range(tags)))
 for end in range(tags):
  for first in range(tags):
   total=0
   for mid in product(labels,repeat=p-1):
    pts=((0,0),)+mid+((0,end),)
    score=1
    for i,((x,a),(y,b)) in enumerate(zip(pts,pts[1:])):
     if ((b-a)%tags)!=(first if i==0 else 0):score=0;break
     dx=(y-x)%q
     if dx>1:score=0;break
     score*=signs(dx)
    total+=score
   yield end,first,total
count=0
for p,q,tags in [(2,4,3),(3,4,3),(4,8,3),(5,8,3),(2,4,9),(3,4,9)]:
 M=list(shifts(p,q,tags)); assert all(z==int(i==j) for i,j,z in M);count+=len(M)
 print('identity matrix',p,q,tags,len(M))
print('total integral entries',count)
# Counter wrap at q=p, an essential control.
test=list(shifts(4,4,1))
assert test==[(0,0,2)]
print('wrap at four edges and four labels',test)
# Direct trace with both endpoints fixed in the signed binary branch.
checks=0
for p in range(2,8):
 for e in (-1,1):
  pts=[(1,)+v+(e,) for v in product([-1,1],repeat=p-1)]
  for k in range(1,p+1):
   for subset in combinations(range(p),k):
    val=sum(prod(v[i]*v[i+1] for i in subset) for v in pts)
    assert val==(e*2**(p-1) if k==p else 0)
    checks+=1
print('subset traces',checks)
# Rational coefficient recovery under one fixed graph.
N=0
for a,b,c in product([Q(i,3) for i in range(-6,7)],repeat=3):
 r=(c-2*a-b)/3
 col=(0,1,1); rows=[]
 for n in range(3):
  rows.append(col)
  col=(col[1],col[0],2*col[2])
 assert tuple(sum(t*u for t,u in zip((b-r,a,r),row)) for row in zip(*rows))==(a,b,c)
 N+=1
print('graph orbits reconstructed',N)
