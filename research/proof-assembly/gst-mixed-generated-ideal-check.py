"""Check whether I_10 generates the intersection's degree 12 part.
This is enough for all later degrees if I is generated through degree 11.
Finite-field lower bound lifts because individual CI Hilbert ranks and
stack surjectivity at degree 10 hold in characteristic zero and mod 101.
"""
import os
os.environ['GST_TEST_DEGREE']='10'
import importlib.util,pathlib,itertools as it
import numpy as np
sp=importlib.util.spec_from_file_location('fr',pathlib.Path(__file__).with_name('gst-mixed-frame-check.py'));g=importlib.util.module_from_spec(sp);sp.loader.exec_module(g);m=g.m
p=m.PCHAR

def kernel(B):
    A=B.copy();r=0;piv=[]
    for j in range(A.shape[1]):
        ix=np.flatnonzero(A[r:,j])
        if not len(ix):continue
        i=r+ix[0];A[[r,i]]=A[[i,r]];A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
        ids=np.flatnonzero(A[r+1:,j])+r+1
        A[ids,j:]=(A[ids,j:]-A[ids,j,None]*A[r,j:])%p
        piv.append(j);r+=1
        if r==len(A):break
    non=[j for j in range(A.shape[1]) if j not in set(piv)]
    K=np.zeros((A.shape[1],len(non)),np.int32);K[non,np.arange(len(non))]=1
    for row,j in reversed(list(enumerate(piv))):K[j]=-(A[row,j+1:]@K[j+1:])%p
    assert not np.any((B@K)%p)
    return K

def hilbert(s,deg):
    a=[1]+[0]*s
    for d in deg:
        b=[sum(a[j-i] for i in range(min(j,d-1)+1)) for j in range(s+1)];a=b
    return a[s]

def verify():
    pols=[m.P,g.translated_dist(4,(0,1,2,3,4,5))];K10={}
    for k in m.cols:
        A=[]
        for P in pols:A.append(np.array(list(g.Basis(m.mat(P,k)).rows.values()),np.int32))
        for a in g.TWO:R,C=g.compressed_plane(a,k);A.append(R)
        A=np.vstack(A);K10[k]=kernel(A)
        print('I10 parity',k,'dimension',K10[k].shape[1],flush=True)
    assert sum(K.shape[1] for K in K10.values())==187
    for s in (11,12,13,14):
        targets={}
        for e in m.mons(6,s):targets.setdefault(m.key(e),[]).append(e)
        B={k:g.Basis(np.zeros((0,len(es)),np.int32)) for k,es in targets.items()}
        idx={k:{e:i for i,e in enumerate(es)} for k,es in targets.items()}
        for u in m.mons(6,s-10):
            k0=m.key(u)
            for k,K in K10.items():
                kk=tuple(a^b for a,b in zip(k,k0));r=[];j=[]
                for jj,e in enumerate(m.cols[k]):
                    v=tuple(a+b for a,b in zip(e,u))
                    if max(v)<=8:r.append(idx[kk][v]);j.append(jj)
                C=np.zeros((K.shape[1],len(targets[kk])),np.int32);C[:,r]=K[j].T
                B[kk].add(C)
        rank=sum(len(v.rows) for v in B.values())
        expected=hilbert(s,[9]*6)-2*hilbert(s,[2,8,4,6,5,5])-18*hilbert(s,[1,9]*3)
        print('degree',s,'rank',rank,'expected',expected,'defect',expected-rank,flush=True)
        assert rank<=expected
        if s==11:assert (rank,expected)==(996,1238)
        if s==12:assert (rank,expected)==(2770,2770)
        if rank==expected:break
    assert s==12
if __name__=='__main__':verify()
