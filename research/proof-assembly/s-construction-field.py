"""Run the S construction field with Python 3. No packages or network required."""
from fractions import Fraction
from itertools import product
from argparse import ArgumentParser

def jump(c,d):
    q = (5,15,15,21)
    return 3*q[(c+4*d)//3]-q[c]-24*d

def choose(x,y):
    if y <= -200 or -120 <= y < -40:
        return 0
    if y < -120 or (-8 <= y <= 24 and x in (16,6,24,-6)) or (y >= 88 and x == 18):
        return 1
    return -1

def observe(E,D):
    # Direct physical graph. E may be replaced by its residue modulo 3*D.
    def J(a):
        return jump(4*(a*E%D)//D,a*E//D%3)
    j = J(1)
    return J(4)-4*j,J(16)-16*j

def compile_s(signs):
    signs = tuple(signs)
    M = 3**(len(signs)+1)
    K,energy,step,place = 0,1,4,1
    for s in signs:
        if s not in (-1,0,1):
            raise ValueError('Only signed ternary pulses are legal.')
        D = 3*place
        for b in range(3):
            if choose(*observe(energy,D)) == s:
                break
            energy = energy*step%M
        else:
            raise ArithmeticError('Unreachable graph state')
        K += b*place
        step = step**3%M
        place = D
    assert energy == pow(4,K,M) and K < place
    return K

def read(K,n):
    E = pow(4,K,3**(n+1))
    return tuple(choose(*observe(E,3**(i+1))) for i in range(n))

def digits(v):
    while v:
        v,d = divmod(v+1,3)
        yield d-1

def encode_scalar(q):
    p,d = list(digits(q.numerator)),list(digits(q.denominator))
    n = max(len(p),len(d))
    s = [z for pair in zip(p+[0]*(n-len(p)),d+[0]*(n-len(d))) for z in pair]
    return compile_s(s),n

def scalar(K,n):
    s = read(K,2*n)
    a,b = (sum(s[2*i+j]*3**i for i in range(n)) for j in (0,1))
    if b <= 0:
        raise ValueError('The denominator track must be positive.')
    return Fraction(a,b)

# One fixed slot list. A sign zero idles the whole pair of memory steps.
def term_slots(term,left=False,sign=1):
    op = term[0]
    if op == 'seed':
        return [(left,term[1],sign)]
    if op == 'add':
        return term_slots(term[1],left,sign)+term_slots(term[2],left,sign)
    if op == 'neg':
        return term_slots(term[1],left,-sign)
    if op == 'act':
        return (term_slots(term[2],not left,sign)+[(left,term[1],1)]
                +term_slots(term[2],not left,-sign)+[(left,term[1],-1)])
    raise ValueError(op)

def run(slots,K,memory,actions,add,scale,offset=0):
    x,y = memory
    for (left,key),s in zip(slots,read(K,offset+len(slots))[offset:]):
        for p in ((s,0) if left else (0,s)):
            x,y = y,add(x,scale(p,actions[key](y)))
    return x,y

def curvature():
    # Repository CM operators J and M. No entry for the commutator.
    z = ('seed','z')
    jm = ('act','J',('act','M',z))
    mj = ('act','M',('act','J',z))
    w = term_slots(('add',jm,('neg',mj)))
    slots = [(l,key) for l,key,_ in w]
    ops = {'J':lambda a:(a[1],-a[0]),'M':lambda a:(0,2*a[1]),'z':lambda _:(1,0)}
    plus = lambda a,b:(a[0]+b[0],a[1]+b[1])
    scale = lambda p,a:(p*a[0],p*a[1])
    K = compile_s(s for _,_,s in w)
    for a,b,c,d in product(range(-2,3),repeat=4):
        assert run(slots,K,((a,b),(c,d)),ops,plus,scale)==((a,b),(c,d+2))
    # DOT incidence and genuine nonzero reference signals, same exponent.
    P = compile_s([1,-1,-1,1]+[s for _,_,s in w])
    assert P%81 == 15
    signs = read(P,4)
    b = run(slots,P,((0,0),(0,0)),ops,plus,scale,4)[1]
    assert b == (0,2)
    for x in product(range(-2,3),repeat=2):
        a = (7,-5)
        y = [(12,5),(-14,4)]
        def route(i,r):
            return plus(r,scale(i,ops['J'](r)))
        live = ref = issue = (0,0)
        inc = [0]*4
        for s,(i,j) in zip(signs,[(1,1),(1,0),(0,1),(0,0)]):
            inc[i] += s
            inc[2+j] -= s
            z = plus(a,scale(j,b))
            B = plus(route(i,x),y[j])
            T = plus(route(i,plus(x,z)),y[j])
            assert B != (0,0)
            live = plus(live,scale(s,T))
            ref = plus(ref,scale(s,B))
            issue = plus(issue,scale(s,plus(T,scale(-1,B))))
        assert inc == [0]*4 and ref == (0,0)
        assert live == issue == ops['J'](b) == (2,0)
    return K,len(slots),P

# S before a native point is selected. Compute the defining polynomials
# from the scalar 1 and multiplication by individual formal coordinates.
def raw_birth():
    def add(a,b):
        m = a.copy()
        for k,v in b.items():
            m[k] = m.get(k,0)+v
        return {k:v for k,v in m.items() if v}
    def scale(p,a):
        return {k:p*v for k,v in a.items() if p*v}
    ops = {'1':lambda _:{'':1}}
    for key in 'xyzt':
        ops[key] = lambda a,k=key:{''.join(sorted(k+i)):j for i,j in a.items()}
    # Same fixed layout for every sign assignment on the quadratic words.
    monomials = ('xx','xy','xz','xt','yy','yz','yt','zz','zt','tt')
    words = [term_slots(('act',i,('act',j,('seed','1')))) for i,j in monomials]
    slots = [(l,k) for w in words for l,k,_ in w]
    coeffs = {'xy':1,'zt':-1}
    K = compile_s(s*coeffs.get(m,0) for m,w in zip(monomials,words) for _,_,s in w)
    out = run(slots,K,({'x':7},{}),ops,add,scale)
    assert out == ({'x':7},{'xy':1,'tz':-1})
    return K,len(slots),out[1]

def test():
    for t in range(64):
        obs = [observe(t+64*d,64) for d in range(3)]
        assert {choose(*p) for p in obs} == {-1,0,1}
    print('Passed all 192 local observations.')
    for n in range(9):
        for K in range(3**n):
            s = read(K,n)
            assert compile_s(s)==K
            assert not n or compile_s(s[:-1])==K%(3**(n-1))
    print('Passed all 9841 exponent windows through eight rows and all prefix checks.')
    for a,b in product(range(-100,101),range(1,32)):
        q = Fraction(a,b)
        assert scalar(*encode_scalar(q))==q
    print('Passed 6231 signed rational inputs.')
    K,m,P = curvature()
    print(f'CM commutator passed on 625 starting memories. K = {K}, rows = {m}.')
    print(f'Closed S packet and word on one graph passed with 25 incoming memories. K = {P}, rows = {m+4}.')
    K,m,w = raw_birth()
    print(f'Raw polynomial {w} from unit and coordinates. K = {K}, rows = {m}.')

if __name__ == '__main__':
    args = ArgumentParser(description=__doc__)
    args.add_argument('--signs',help='Use p for plus, m for minus and 0 for idle.')
    args.add_argument('--scalar',type=Fraction)
    a = args.parse_args()
    if a.signs is not None:
        s = tuple({'p':1,'m':-1,'0':0}[v] for v in a.signs)
        K = compile_s(s)
        print('K =',K,'read =',read(K,len(s)))
    elif a.scalar is not None:
        K,n = encode_scalar(a.scalar)
        print('K =',K,'rows =',2*n,'value =',scalar(K,n))
    else:
        test()
