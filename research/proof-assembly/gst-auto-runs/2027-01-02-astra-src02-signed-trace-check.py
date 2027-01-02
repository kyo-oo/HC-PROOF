"""Coefficient tests for the filtration, exceptional push and minimum-order rules."""
from math import factorial, comb
from itertools import product


def main():
    exponent_checks = 0
    for r in (1,2,3):
        for m in (2,3,4,5):
            largest = -1
            for cs in product(range(3*m),repeat=r):
                for b in (0,1,2):
                    estimate = b + sum(c//m for c in cs)
                    if estimate <= 2:
                        largest=max(largest,b+sum(cs))
                    exponent_checks += 1
            assert largest==r*(m-1)+2*m
    for ell in (3,5,7,11,13,17,19,23,29,31):
        for a in range(1,8):
            assert factorial(a*ell) % (ell**a)==0
    for g in range(1,65):
        def push(q):
            assert q <= g+1
            return (-1)**g if q==g+1 else 0
        assert sum(comb(g,i)*(-1)**i*push(i) for i in range(1,g+1))==0
        assert sum(comb(g,i)*(-1)**i*push(i+1) for i in range(g+1))==1
    # Sign pairs on B. For a monic form, content is negative max pole order.
    for orders in product(range(-3,4), repeat=4):
        m=min((0,)+orders)
        assert -m==max((0,)+tuple(-i for i in orders))
        for shift in (-2,-1,1,2):
            assert min(x+shift for x in (0,)+orders)==m+shift
    print("OK",exponent_checks,"filtration cases; 70 levels; 64 blowup signs; 2401 content cases")


if __name__=="__main__":
    main()
