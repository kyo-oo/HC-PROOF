"""Exact mod-101 certificates for multiple allowed Hodge-locus cycle sums.
Finite-field ranks give lower bounds in char 0; the proof supplies matching
upper bounds from actual complete-intersection Hilbert series.
"""
import itertools as it
from collections import defaultdict
import numpy as np
import os

PCHAR=101; D=int(os.environ.get("GST_TEST_DEGREE",10)); N=6; BOUND=8
rho=32; gamma=46
assert pow(rho,20,PCHAR)==1 and pow(rho,10,PCHAR)==100 and pow(rho,4,PCHAR)!=1
assert gamma*gamma%PCHAR==(-5)%PCHAR
assert (pow(rho,5,PCHAR)*(1+2*(pow(rho,4,PCHAR)+pow(rho,-4,PCHAR))))%PCHAR in (gamma,-gamma%PCHAR)

# Aoki determinant, up to an overall orientation sign.
P={tuple(2*i for i in s)+(4,):(-1)**sum(s[i]>s[j] for i in range(5) for j in range(i+1,5))*4000*gamma%PCHAR for s in it.permutations(range(5))}
PAIRS=((0,1),(2,3),(4,5))

def plane(a):
    Q={}; aa=(a,)*3 if isinstance(a,int) else a
    for ts in it.product(range(9),repeat=3):
        b=[0]*N;v=1
        for (i,j),t,a0 in zip(PAIRS,ts,aa):
            root=rho*pow(rho,2*a0,PCHAR)%PCHAR
            b[i]=t;b[j]=8-t;v=v*(-10)*pow(root,t+1,PCHAR)%PCHAR
        Q[tuple(b)]=v
    return Q

def mons(n,d):
    if n==0:
        if d==0:yield ()
        return
    for i in range(max(0,d-BOUND*(n-1)),min(BOUND,d)+1):
        for x in mons(n-1,d-i):yield (i,)+x

def rank(A):
    A=A.copy();r=0
    for col in range(A.shape[1]):
        ix=np.flatnonzero(A[r:,col])
        if not len(ix):continue
        j=ix[0]+r;A[[r,j]]=A[[j,r]]
        A[r,col:]=A[r,col:]*pow(int(A[r,col]),-1,PCHAR)%PCHAR
        if r+1<len(A):
            hit=np.nonzero(A[r+1:,col])[0]+r+1
            if len(hit):A[hit,col:]=(A[hit,col:]-A[hit,col,None]*A[r,col:])%PCHAR
        r+=1
        if r==A.shape[0]:break
    return r

def key(e):return tuple((e[i]+e[j])%2 for i,j in PAIRS)
cols=defaultdict(list);rows=defaultdict(list)
for e in mons(N,D):cols[key(e)].append(e)
for e in mons(N,D+24):rows[key(e)].append(e)
assert D!=10 or sum(map(len,cols.values()))==2967

def mat(pol,k):
    rr={e:i for i,e in enumerate(rows[k])};A=np.zeros((len(rr),len(cols[k])),np.int32)
    for j,e in enumerate(cols[k]):
        for b,v in pol.items():
            f=tuple(a+b for a,b in zip(e,b));i=rr.get(f)
            if i is not None:A[i,j]=v%PCHAR
    return A

# Pair-sum parity is preserved by every residue polynomial. The four
# independent blocks therefore give the exact total modular rank.
if __name__=='__main__':
    assert D==10, 'legacy direct trial is degree ten; use frame checker for degree nine'
    counts=[0]*4; stacks=[0]*4; plus=[0]*4; minus=[0]*4; one=0; horizontal=[0]*4
    for k in cols:
        A=mat(P,k);one+=rank(A)
        Q=[];S=np.zeros_like(A)
        for i in range(4):
            B=mat(plane(i),k);Q.append(B);S=(S+B)%PCHAR
            counts[i]+=rank(B);stacks[i]+=rank(np.vstack([A]+Q))
            horizontal[i]+=rank(np.hstack([A]+Q).T);plus[i]+=rank((A+S)%PCHAR);minus[i]+=rank((A-S)%PCHAR)
        print('block',k,'partial',one,counts,stacks,plus,minus,horizontal,flush=True)
    assert one==877 and counts==[57]*4
    assert stacks[0]==plus[0]==minus[0]==934
    print('TOTAL: Aoki',one,'planes',counts,'stacked',stacks,'sum+',plus,'sum-',minus,'horizontal',horizontal,flush=True)
