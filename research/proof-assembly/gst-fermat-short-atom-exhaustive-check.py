"""Exact exclusion/search of top even-support atoms of length <= 6.
Hashing only filters candidates: equality of complete signatures forces
hash equality, and all cross-parity hash collisions are checked exactly.
"""
import importlib.util,pathlib,sys
from math import gcd,comb
import numpy as np
sp=importlib.util.spec_from_file_location('s',pathlib.Path(__file__).with_name('gst-fermat-short-even-atom.py'));s=importlib.util.module_from_spec(sp);sp.loader.exec_module(s);aux=s.aux

def search(d):
    ell,_,B=s.topfunc(d);u=[u for u in range(1,d//2+1) if gcd(u,d)==1]
    sig=[None]+[tuple(ua*a%d for ua in u) for a in range(1,d)]
    bits=np.array([0]+[0 if 2*a==d else ell[min(a,d-a)-1] for a in range(1,d)],np.uint8)
    rng=np.random.default_rng(20261207);weights=[int(x) for x in rng.integers(0,2**64-1,size=len(u),dtype=np.uint64)]
    h=np.array([0]+[sum(x*w for x,w in zip(sig[a],weights))%(2**64) for a in range(1,d)],np.uint64)
    n=comb(d+1,3);keys=np.empty(n,np.uint64);parity=np.empty(n,np.uint8);code=np.empty(n,np.uint32);i=0
    for a in range(1,d):
        for b in range(a,d):
            size=d-b;k=i+size
            keys[i:k]=h[b:]+np.uint64((int(h[a])+int(h[b]))%(2**64));parity[i:k]=bits[b:]^bits[a]^bits[b]
            code[i:k]=a*d*d+b*d+np.arange(b,d,dtype=np.uint32);i=k
    assert i==n
    overlap=np.intersect1d(keys[parity==0],keys[parity==1]);print('degree',d,'triples',n,'cross-parity hash keys',len(overlap),flush=True)
    for key in overlap:
        ids=np.flatnonzero(keys==key);groups={}
        for i in ids:
            a,r=divmod(int(code[i]),d*d);b,c=divmod(r,d)
            t=tuple(x+y+z for x,y,z in zip(sig[a],sig[b],sig[c]));bit=int(parity[i]);other=groups.get((t,1-bit))
            if other is not None:
                w=(a,b,c)+tuple(d-x for x in other);assert aux.hodge(d,w) and B.witness(aux.mask(d,w)) is None
                print('FOUND',w,flush=True);return w
            groups[t,bit]=(a,b,c)
    print('NO top atom of length <=6',d,flush=True);return None
if __name__=='__main__':
    for d in map(int,sys.argv[1:] or ('35','420')):search(d)
