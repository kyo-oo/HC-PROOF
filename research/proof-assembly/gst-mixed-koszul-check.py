"""Exact modular test of Tor_2(C)_11 for the mixed residue frames.
C is cokernel of S/intersection(I_i) -> direct sum S/I_i.
We test the dual Koszul map on C_9^*, using the independent rows
of each multiplication matrix as coordinates on (S/I_i)_9^*.
No assumption on equality of mod-p and complex C_9 dimensions is needed:
this is equivalent to surjectivity onto the direct sum of the individual
CI quotients in the proof note, whose dimensions are constant.
"""
import os
os.environ['GST_TEST_DEGREE']='9'
import pathlib,importlib.util,itertools as it
import numpy as np
sp=importlib.util.spec_from_file_location('frame',pathlib.Path(__file__).with_name('gst-mixed-frame-check.py'));g=importlib.util.module_from_spec(sp);sp.loader.exec_module(g);m=g.m
p=m.PCHAR

def null_relations(A):
    # Row dependencies of stack A; augment by identity and eliminate.
    B=A.copy();L=np.eye(len(B),dtype=np.int32);r=0
    for j in range(B.shape[1]):
        ix=np.flatnonzero(B[r:,j])
        if not len(ix):continue
        i=r+ix[0];B[[r,i]]=B[[i,r]];L[[r,i]]=L[[i,r]]
        inv=pow(int(B[r,j]),-1,p);B[r,j:]=B[r,j:]*inv%p;L[r]=L[r]*inv%p
        ids=np.flatnonzero(B[r+1:,j])+r+1
        c=B[ids,j,None].copy();B[ids,j:]=(B[ids,j:]-c*B[r,j:])%p;L[ids]=(L[ids]-c*L[r])%p
        r+=1
        if r==len(B):break
    assert not np.any(B[r:]);return L[r:]

def relations(anchors,planes):
    """For each parity key, list (n_rel, [embedded rows per source])."""
    result={}
    pols=[m.P]+([g.translated_dist(4,(0,1,2,3,4,5))] if anchors==2 else [])
    for k in m.cols:
        Bs=[]
        for P in pols:
            A=m.mat(P,k);b=g.Basis(A);Bs.append(np.array(list(b.rows.values()),dtype=np.int32))
        for a in planes:
            R,C=g.compressed_plane(a,k);Bs.append(R)
        A=np.vstack(Bs);L=null_relations(A)
        assert not np.any((L@A)%p)
        n=len(L);start=0;chunks=[]
        for B in Bs:
            # A relation is a tuple of functionals, with zero sum.
            chunks.append((L[:,start:start+len(B)]@B)%p);start+=len(B)
        assert not np.any(sum(chunks)%p)
        result[k]=(n,chunks)
        print('degree-9 parity',k,'quotient dims',len(A),'rel',n,flush=True)
    return result

def modular_product(A,B):
    # Integer-exact BLAS: each scalar and every partial sum is an integer
    # of absolute magnitude <= inner_dim*(p-1)^2 < 2^53.
    assert A.shape[1]==B.shape[0] and A.shape[1]*(p-1)**2 < 2**53
    return (A.astype(np.float64)@B.astype(np.float64)%p).astype(np.int32)

def kernel(A):
    # Forward elimination; then back-substitute to give all kernel columns.
    A=A.copy();r=0;piv=[]
    for j in range(A.shape[1]):
        ix=np.flatnonzero(A[r:,j])
        if not len(ix):continue
        i=r+ix[0];A[[r,i]]=A[[i,r]];A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
        ids=np.flatnonzero(A[r+1:,j])+r+1
        A[ids,j:]=(A[ids,j:]-A[ids,j,None]*A[r,j:])%p
        piv.append(j);r+=1
        if r==A.shape[0]:break
    non=[j for j in range(A.shape[1]) if j not in set(piv)]
    K=np.zeros((A.shape[1],len(non)),np.int32);K[non,np.arange(len(non))]=1
    for row,j in reversed(list(enumerate(piv))):
        K[j]=(-modular_product(A[row:row+1,j+1:],K[j+1:])[0])%p
    return K

def addkey(a,b):return tuple(x^y for x,y in zip(a,b))
def wedgekey(w):return tuple(sum(int(i//2==j) for i in w)%2 for j in range(3))


def verify(anchors,planes):
    R=relations(anchors,planes);nrel=sum(n for n,_ in R.values())
    pairs=list(it.combinations(range(6),2));triples=list(it.combinations(range(6),3))
    colidx={k:{e:i for i,e in enumerate(xs)} for k,xs in m.cols.items()}
    mons8={}
    for e in m.mons(6,8):mons8.setdefault(m.key(e),[]).append(e)
    allrank=0
    for parity in it.product((0,1),repeat=3):
        # Total parity = monomial parity XOR wedge parity. Contraction and
        # insertion of the same index into wedge preserve this quantity.
        if sum(parity)%2!=1:continue
        blocks={};width=0
        for w in pairs:
            k=addkey(parity,wedgekey(w));n,_=R[k];blocks[w]=(k,width,width+n);width+=n
        K=np.eye(width,dtype=np.int32)
        for i in range(anchors+len(planes)):
            for T in triples:
                k8=addkey(parity,wedgekey(T));es=mons8[k8]
                A=np.zeros((len(es),width),np.int32)
                for pos,j in enumerate(T):
                    w=tuple(x for x in T if x!=j);k,lo,hi=blocks[w]
                    if lo==hi:continue
                    assert addkey(k8,wedgekey((j,)))==k
                    ix=[];cols=[]
                    for r,e in enumerate(es):
                        f=list(e);f[j]+=1
                        if f[j]<=8:ix.append(r);cols.append(colidx[k][tuple(f)])
                    A[ix,lo:hi]=((-1)**pos*R[k][1][i][:,cols].T)%p
                if K.shape[1]:
                    B=modular_product(A,K);L=kernel(B)
                    if L.shape[1]<K.shape[1]:K=modular_product(K,L)
                if K.shape[1]==0:break
            print('partial',parity,'source',i,'kernel dim',K.shape[1],flush=True)
            if K.shape[1]==0:break
        print('Koszul parity',parity,'rank',width-K.shape[1],'of',width,flush=True)
        allrank+=width-K.shape[1]
    print('TOTAL anchors',anchors,'planes',len(planes),'rank',allrank,'of',15*nrel,flush=True)
    return allrank,15*nrel

if __name__=='__main__':
    import sys
    if '--two' in sys.argv:assert verify(2,g.TWO)==(6354,6600)
    else:assert verify(1,g.ONE)==(1590,1590)
