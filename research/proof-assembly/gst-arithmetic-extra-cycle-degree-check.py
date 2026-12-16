"""Exact ordinary-reduction degrees for E: y^2=x^3-x+1.

Only primes where the Frobenius-order discriminant is fundamental
are used, so the actual geometric CM order is automatically maximal.
The point count is an exact quadratic-residue enumeration.
"""
from math import isqrt
import numpy as np
import sympy as sp

def fundamental(discriminant):
    def squarefree(value):
        return all(exponent == 1 for exponent in sp.factorint(abs(value)).values())
    if discriminant % 4 == 1:
        return squarefree(discriminant)
    return (discriminant % 4 == 0 and (discriminant // 4) % 4 in (2, 3)
            and squarefree(discriminant // 4))

def frobenius_trace(prime):
    assert 5 <= prime <= 2_000_000 and sp.isprime(prime)
    values = np.arange(prime, dtype=np.int64)
    residues = np.full(prime, -1, dtype=np.int8)
    residues[(values * values) % prime] = 1
    residues[0] = 0
    cubic = ((values * values % prime) * values - values + 1) % prime
    return -int(residues[cubic].sum(dtype=np.int64))

def sample(start):
    prime = int(sp.nextprime(start))
    while True:
        trace = frobenius_trace(prime)
        discriminant = trace**2 - 4*prime
        assert discriminant < 0
        if trace % prime and fundamental(discriminant):
            break
        prime = int(sp.nextprime(prime))
    least_norm = (-discriminant + 3) // 4
    lower = isqrt(4*least_norm)
    if lower*lower < 4*least_norm:
        lower += 1
    d1 = lower // 2
    d2 = lower - d1
    assert d1*d2 >= least_norm
    return prime,trace,discriminant,least_norm,lower

if __name__ == "__main__":
    print("p, trace, discr(End E_p), min non-scalar norm, exact minimum degree")
    for magnitude in (100,500,1000,5000,10000,50000,100000,500000,1000000):
        print(*sample(magnitude), sep=", ")
