"""Exact modular direct-sum certificate, retaining echelon rows."""
import importlib.util, pathlib
import numpy as np
sp=importlib.util.spec_from_file_location('mix',pathlib.Path(__file__).with_name('gst-mixed-residue-source-rank-check.py')); m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m)
p=m.PCHAR
class Basis:
    def __init__(self,A):
        self.rows={};self.width=A.shape[1];self.add(A)
    def copy(self):
        b=object.__new__(Basis);b.rows=dict(self.rows);b.width=self.width;return b
    def add(self,A):
        A=A.copy()
        for col,v in sorted(self.rows.items()):
            hit=np.flatnonzero(A[:,col]);A[hit,col:]=(A[hit,col:]-A[hit,col,None]*v[col:])%p
        before=len(self.rows)
        while len(A):
            nz=np.flatnonzero(np.any(A,axis=0))
            if not len(nz):break
            col=int(nz[0]);j=int(np.flatnonzero(A[:,col])[0]);v=A[j].copy()*pow(int(A[j,col]),-1,p)%p
            self.rows[col]=v; A=np.delete(A,j,axis=0);hit=np.flatnonzero(A[:,col]);A[hit,col:]=(A[hit,col:]-A[hit,col,None]*v[col:])%p
        return len(self.rows)-before

def compressed_plane(a,k):
    # Each multidegree has one image generator and one input functional.
    # Explicit matrix is used to extract the first nonzero row/column
    # of each block; the rank-one identity follows from the geometric series.
    Q=m.mat(m.plane(a),k)
    input_groups={}; output_groups={}
    for j,e in enumerate(m.cols[k]):input_groups.setdefault(tuple(e[i]+e[jj] for i,jj in m.PAIRS),[]).append(j)
    for j,e in enumerate(m.rows[k]):output_groups.setdefault(tuple(e[i]+e[jj]-8 for i,jj in m.PAIRS),[]).append(j)
    R=[];C=[]
    for s,js in input_groups.items():
        if max(s)>8:continue
        rr=output_groups[s];r=rr[0];j=js[0]
        assert Q[r,j]
        # Verify outer-product identity exactly on every block.
        B=Q[np.ix_(rr,js)];assert np.array_equal(B*int(Q[r,j])%p,Q[rr,j,None]*Q[r,js][None,:]%p)
        R.append(Q[r]); C.append(Q[:,j])
    return np.array(R),np.array(C)
def translated_dist(j,sh):
    out={}
    for e,v in m.P.items():
        f=list(e);f[5],f[j]=f[j],f[5]
        out[tuple(f)]=v*pow(m.rho,2*sum(a*b for a,b in zip(f,sh)),p)%p
    return out

ONE=[(0, 0, 0), (1, 1, 1), (9, 9, 1), (5, 2, 6), (8, 4, 3), (7, 5, 8), (2, 8, 0), (2, 4, 7), (5, 3, 7), (3, 7, 3), (2, 5, 9), (0, 1, 4), (7, 1, 0), (9, 5, 7), (8, 9, 6), (3, 3, 2), (7, 4, 9), (1, 9, 9), (3, 6, 6), (6, 7, 2), (9, 3, 4), (8, 0, 8), (4, 8, 1), (5, 7, 5)]
TWO=[(0, 0, 0), (9, 9, 1), (5, 2, 6), (8, 4, 3), (7, 5, 8), (2, 8, 0), (2, 4, 7), (5, 3, 7), (3, 7, 3), (1, 2, 1), (2, 5, 9), (0, 1, 4), (7, 1, 0), (9, 5, 7), (8, 9, 6), (3, 3, 2), (7, 4, 9), (1, 9, 9)]
GENERIC=[(0, 0, 0), (1, 1, 1), (9, 9, 1), (5, 2, 6), (8, 4, 3), (7, 5, 8), (2, 8, 0), (2, 4, 7), (5, 3, 7), (3, 7, 3), (0, 1, 4), (8, 9, 6), (3, 3, 2), (6, 7, 2)]

def verify(anchors,planes):
    d=m.D; ar={9:750,10:877}[d]; pr={9:52,10:57}[d]
    bs={}
    for k in m.cols:
        A=m.mat(m.P,k);bs[k]=(Basis(A),Basis(A.T) if d==10 else None)
    assert sum(len(r.rows) for r,c in bs.values())==ar
    if d==10:assert sum(len(c.rows) for r,c in bs.values())==ar
    if anchors==2:
        P2=translated_dist(4,(0,1,2,3,4,5));dr=dc=0
        for k,(r,c) in bs.items():
            B=m.mat(P2,k);dr+=r.add(B);dc+=c.add(B.T)
        assert dr==dc==ar
    for a in planes:
        dr=dc=0
        for k,(r,c) in bs.items():
            R,C=compressed_plane(a,k);dr+=r.add(R)
            if d==10:dc+=c.add(C)
        assert dr==pr and (d!=10 or dc==pr),(a,dr,dc)
    v=sum(len(r.rows) for r,c in bs.values())
    assert v==anchors*ar+len(planes)*pr
    if d==10:assert sum(len(c.rows) for r,c in bs.values())==v
    print('PASS: degree',d,'anchors',anchors,'planes',len(planes),'vertical rank',v,'horizontal rank',v if d==10 else 'not needed',flush=True)

if __name__=='__main__':
    assert set(GENERIC)<=set(ONE)
    if m.D==10:
        verify(1,ONE);verify(2,TWO);verify(1,GENERIC)
    elif m.D==9:verify(1,GENERIC)
    else:raise ValueError('Run degree 9 or 10 only')
