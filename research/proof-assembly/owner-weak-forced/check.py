#!/usr/bin/env python3
"""Exact independent visible-fold, primitive-tag and majority checks."""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from random import Random
from collections import Counter
from math import comb


def matmul(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def transpose(A):
    return list(map(list,zip(*A)))
def rref(A):
    A=[[F(x) for x in row] for row in A]; piv=[]; i=0
    for j in range(len(A[0])):
        h=next((k for k in range(i,len(A)) if A[k][j]),None)
        if h is None:continue
        A[i],A[h]=A[h],A[i]
        t=A[i][j]; A[i]=[x/t for x in A[i]]
        for k in range(len(A)):
            if k!=i:
                t=A[k][j]; A[k]=[x-t*y for x,y in zip(A[k],A[i])]
        piv.append(j);i+=1
        if i==len(A):break
    return A,piv
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def inv(A):
    n=len(A); U,p=rref([row+e for row,e in zip(A,eye(n))])
    assert p==list(range(n))
    return [row[n:] for row in U]
def visible():
    rng=Random(12345); total=0
    for a,b,r in product(range(1,7),range(1,7),range(1,7)):
        if r>min(a,b): continue
        L=[[rng.randint(-4,4) for j in range(r)] for i in range(a)]
        R=[[rng.randint(-4,4) for j in range(b)] for i in range(r)]
        P=matmul(L,R)
        rows=rref(transpose(P))[1]; d=len(rows)
        if not d:continue
        E=[P[i] for i in rows]; cols=rref(E)[1]
        U=inv([[row[c] for c in cols] for row in E])
        W=[[0]*d for _ in range(b)]
        for i,c in enumerate(cols):W[c]=U[i]
        assert matmul(E,W)==eye(d)
        PW=matmul(P,W)
        # Σ is the native image of the exact signature-preserving idempotent.
        S=[[0]*a for _ in range(a)]
        for i,row in enumerate(rows):
            S[row]=[v[i] for v in PW]
        assert matmul(S,S)==S
        assert matmul(transpose(S),P)==P
        assert len(rref(S)[1])==d
        T=[[0]*a for _ in range(a)]
        for j in range(d-1):
            T[rows[j+1]]=[x+row[j] for x,row in zip(T[rows[j+1]],PW)]
        z=[[int(i==rows[0])] for i in range(a)]
        for j in range(d):
            assert matmul(transpose(z),P)==[E[j]]
            z=matmul(T,z)
        assert matmul(transpose(z),P)==[[0]*b]
        total+=1
    print('exact numerical fold matrices and permanent idempotents',total)

def mul(A,B):
    out=Counter()
    for a,x in A.items():
        for b,y in B.items():
            if not a&b:out[a|b]+=x*y
    return {i:x for i,x in out.items() if x}
def add(A,B):
    out=Counter(A);out.update(B);return {i:x for i,x in out.items() if x}
def scale(c,A):return {i:c*x for i,x in A.items()}
def pair(A,B,n):return sum(x*B.get(((1<<n)-1)^i,0) for i,x in A.items())
def tags():
    x=[{1<<i:1} for i in range(4)]
    u=mul(add(x[0],scale(-1,x[1])),add(x[2],scale(-1,x[3])))
    v=mul(add(x[0],scale(-1,x[2])),add(x[1],scale(-1,x[3])))
    du=scale(F(1,6),add(scale(2,u),scale(-1,v)))
    dv=scale(F(1,6),add(scale(2,v),scale(-1,u)))
    Z=[u,v];D=[du,dv]
    assert [[pair(a,b,4) for b in Z] for a in Z]==[[4,2],[2,4]]
    assert [[pair(a,b,4) for b in D] for a in Z]==[[1,0],[0,1]]
    for r in range(1,6):
        tags=[];duals=[]
        for word in product(range(2),repeat=r):
            for dest,base in ((tags,Z),(duals,D)):
                A={0:1}
                for i,j in enumerate(word):
                    A=mul(A,{k<<(4*i):v for k,v in base[j].items()})
                dest.append(A)
        H={1<<i:1 for i in range(4*r)}
        assert all(not mul(H,a) for a in tags+duals)
        assert all(pair(a,b,4*r)==int(i==j) for i,a in enumerate(tags) for j,b in enumerate(duals))
        print('blocks',r,'primitive tag count',len(tags),'full dual Gram verified')

def majority():
    total=0
    for m in range(2,10):
        for d in range(2,7):
            for e in combinations_with_replacement(range(m),d):
                if len(set(e))==1:continue
                count=[1]+[0]*(m-1)
                for k in range(1,12):
                    count=[sum(count[(t-a)%m] for a in e) for t in range(m)]
                    assert sum(count)==d**k
                    assert 2*max(count)<=d**k+(d-2)**k
                    total+=1
    for d in range(2,20):
        for k in range(1,24,2):
            assert 2*sum(comb(k,j)*(d-1)**(k-j) for j in range(0,k+1,2))==d**k+(d-2)**k
    print('exact eigenvalue alphabet depth tests',total,'sharp reflection checked')
def balanced():
    total=0; shell_total=0
    for n in range(65):
        for r in range(65):
            N=n+2*r;q=n+r
            v=[comb(N,q-p) for p in range(n+1)]
            assert min(v)==comb(N,r)
            total+=len(v)
            for s in range(n//2+1):
                assert min(v[s:n-s+1])==comb(N,r+s)
                shell_total+=1
    print('exact all-weight central binomial lower bounds',total)
    print('exact inner-shell threshold checks',shell_total)
if __name__=='__main__':
    visible();tags();majority();balanced();print('PASS')
