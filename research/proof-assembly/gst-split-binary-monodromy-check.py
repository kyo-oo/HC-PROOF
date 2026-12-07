"""Exact checks of split-binary GST join and character counts.
The geometric and complex monodromy proofs are in the companion note.
Finite-field checks here do not establish the complex variation theorem.
"""
from itertools import product
from math import comb, gcd
from sympy import nextprime, primitive_root, Matrix


def rank_mod(A, l):
    A = [[a % l for a in row] for row in A]
    if not A:
        return 0
    r = 0
    for j in range(len(A[0])):
        k = next((k for k in range(r,len(A)) if A[k][j]),None)
        if k is None:
            continue
        A[k], A[r] = A[r], A[k]
        v = pow(int(A[r][j]), -1, l)
        A[r] = [x*v%l for x in A[r]]
        for i in range(r+1,len(A)):
            c = A[i][j]
            if c:
                A[i] = [(x-c*y)%l for x,y in zip(A[i],A[r])]
        r += 1
        if r==len(A):
            break
    return r


def cross_check_braid(d):
    # Good finite field with an exact primitive d-th root, and d!=0.
    l = int(nextprime(1000))
    while (l-1)%d:
        l = int(nextprime(l))
    z = pow(int(primitive_root(l)),(l-1)//d,l)
    assert pow(z,d,l)==1 and all(pow(z,k,l)!=1 for k in range(1,d))
    for k in range(1,d):
        q=pow(z,k,l)
        w=[pow(q,i,l) for i in range(d)]
        assert sum(w)%l==0
        D=[]
        for i in range(d-1):
            v=[0]*d; v[i]=1; v[i+1]=-1; D.append(v)
        def minus(i,v):
            c=(v[i+1]-q*v[i])%l
            return [(c*x)%l for x in D[i]]
        # w is exactly the common kernel inside sum-zero space.
        assert all(not any(minus(i,w)) for i in range(d-1))
        rows=[[int(j==i+1)-q*int(j==i) for j in range(d)] for i in range(d-1)]
        assert rank_mod(rows,l)==d-1
        assert rank_mod(rows+[[1]*d],l)==d-1
        if d>2:
            assert all(rank_mod([w,v],l)==2 for v in D)
            for i in range(d-1):
                for j in (i-1,i+1):
                    if 0<=j<d-1:
                        assert any(minus(j,D[i]))
            assert rank_mod(D+[w],l)==d-1
    return l


def character_hist(d,n):
    # Coefficient in group ring of Z/d. One block has dimensions
    # d-1 at zero and d-2 on every other character.
    hist=[1]+[0]*(d-1)
    w=[d-1]+[d-2]*(d-1)
    for _ in range(n):
        hist=[sum(hist[i]*w[(j-i)%d] for i in range(d)) for j in range(d)]
    return hist


def hodge_rank(d,n):
    if d not in (3,4,6):
        return (d-1)**n
    return sum(comb(n,2*r)*comb(2*r,r)*(d-1)**(n-2*r)*(d-2)**(2*r)
               for r in range(n//2+1))


def count_via_jacobian(d,n):
    # Explicit degrees in each binary Jacobian block. Dimension
    # of the s-graded summand of (1+t+...+t^(d-2))^2.
    local=[sum(i+j==s for i in range(d-1) for j in range(d-1))
           for s in range(2*d-3)]
    good=[]
    units=[u for u in range(1,d) if gcd(u,d)==1]
    for s,m in enumerate(local):
        k=(s+2)%d
        if all(u*k%d in (0,1,d-1) for u in units):
            good.append((s,m))
    hist={0:1}
    for _ in range(n):
        new={}
        for i,a in hist.items():
            for j,b in good:
                new[i+j]=new.get(i+j,0)+a*b
        hist=new
    return hist.get(n*(d-2),0)


def grid_check(d,n):
    # Exact small full matrices: agreement-count law = (-d)^(n-1)
    # times the product of primitive zero-dimensional pairings.
    base=Matrix.eye(d)-Matrix.ones(d)/d
    T=list(product(range(d),repeat=n))
    G=Matrix([[(-d)**(n-1)*prod(base[a,b] for a,b in zip(t,u))
               for u in T] for t in T])
    G2=Matrix([[-(1-d)**sum(a==b for a,b in zip(t,u))/Matrix([[d]])[0,0]
                for u in T] for t in T])
    assert G==G2
    target=(d-1)**n
    assert G.rank()==target
    box=list(product(range(d-1),repeat=n)); ix=[T.index(t) for t in box]
    last=len(T)-1
    diff=Matrix([[G[i,j]-G[i,last]-G[last,j]+G[last,last] for j in ix] for i in ix])
    if d>=3:
        assert diff.det()!=0
    return target


def prod(xs):
    r=1
    for x in xs: r*=x
    return r


if __name__=='__main__':
    for d in range(2,21):
        l=cross_check_braid(d)
        for n in range(2,14):
            h=character_hist(d,n)[0]
            assert h==((d-1)**(2*n)+d-1)//d
            r=hodge_rank(d,n)
            assert r==count_via_jacobian(d,n)
            assert r<=h
        print('d=%d braid mod %d; all character and Jacobian counts agree'%(d,l),flush=True)
    for d,n in [(2,3),(3,2),(3,3),(4,2),(5,2)]:
        print('grid d=%d n=%d exact rank=%d'%(d,n,grid_check(d,n)),flush=True)
    for d in range(2,31):
        for p in range(2,21):
            m=4*p*(d-1)
            s=sum((m-1)**(p-j)*(d-1)**j for j in range(p+1))
            c=sum(comb(p+1,i)*(m-1)**i*(-(m-d))**(p-i) for i in range(p+1))
            assert s==c and 2*s>m*(m+d-2)**(p-1)
    print('551 exact nodal Chern/bound cases verified')
    print('middle primitive source ranks (p=2,3,4,5):')
    for d in range(2,11):
        print(d,[hodge_rank(d,p+1) for p in range(2,6)])
