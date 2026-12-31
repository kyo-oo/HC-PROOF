"""Exact checks of the two-radix S rule, using integer chart observations."""
from itertools import product, combinations
from math import factorial
from pathlib import Path
from runpy import run_path
from random import Random

def base(p,bound):
    a = 1
    while a <= bound:
        a *= p
    return a

def rule(operators,seeds):
    d = len(seeds[0])
    B = base(4,d*(d+1)//2)
    size = max(1, sum(max(sum(map(abs,r)) for r in A) for A in operators),
               sum(max(map(abs,z)) for z in seeds))
    R = base(3,factorial(d)*size**(d*(d+1)//2))
    weights = [R**(B**i) for i in range(len(operators)+len(seeds))]
    return B,R,weights

def combine(operators,seeds,w):
    A = [[sum(t*x for t,x in zip(w,col)) for col in zip(*rows)]
         for rows in zip(*operators)]
    v = [sum(t*x for t,x in zip(w[len(operators):],col)) for col in zip(*seeds)]
    return A,v

def alternating(rows):
    if len(rows)==1:
        return rows[0][0]
    return sum((-1)**i*x*alternating([r[:i]+r[i+1:] for r in rows[1:]])
               for i,x in enumerate(rows[0]))

def occupancy(operators,seeds,w):
    A,v = combine(operators,seeds,w)
    d = len(v)
    result = set()
    waves = []
    for k in range(1,d+1):
        waves.append(v)
        for channels in combinations(range(d),k):
            if alternating([[x[i] for i in channels] for x in waves]):
                result.add(channels)
        v = [sum(x*y for x,y in zip(r,v)) for r in A]
    return result

def check(operators,seeds,grid):
    B,R,weights = rule(operators,seeds)
    packed = occupancy(operators,seeds,weights)
    seen = set()
    for w in product(grid,repeat=len(weights)):
        seen.update(occupancy(operators,seeds,w))
    assert packed == seen, (operators,seeds,packed,seen)
    return max(map(len,packed),default=0)

def test():
    api = run_path(str(Path(__file__).with_name('s-construction-field.py')))
    J = [[0,1],[-1,0]]
    M = [[0,0],[0,2]]
    seed = [[1,0]]
    B,R,w = rule([J,M],seed)
    m = 0
    while 3**m < R:
        m += 1
    p = [0]*(m*(B**2)+1)
    for i in range(3):
        p[m*(B**i)] = 1
    K = api['compile_s'](p)
    got = api['read'](K,len(p))
    assert [3**i for i,e in enumerate(got) if e==1] == w
    assert not any(e<0 for e in got)
    assert check([J,M],seed,range(4)) == 2
    print(f'CM test reached rank 2. B = {B}, R = {R}, K = {K}, rows = {len(p)}.')
    matrices = [[[a,b],[c,d]] for a,b,c,d in product((-1,0,1),repeat=4)]
    for P,Q in product(matrices,repeat=2):
        check([P,Q],seed,range(3))
    print('All 6561 ordered signed two-letter cases passed for the fixed two-channel seed.')
    rng = Random(20261229)
    for _ in range(60):
        pair = [[[rng.randrange(-2,3) for _ in range(3)] for _ in range(3)] for _ in range(2)]
        seed3 = [[rng.randrange(-2,3) for _ in range(3)]]
        check(pair,seed3,range(4))
    print('60 reproducible three-channel cases matched all 64 grid settings per case.')
    A = [[0,0,0],[1,0,0],[0,0,0]]
    B = [[0,0,0],[0,0,0],[1,0,0]]
    assert check([A,B],[[1,0,0]],range(4)) == 2
    print('Two terminal branches span three channels together. One fixed fold reaches exactly two.')

if __name__ == '__main__':
    test()
