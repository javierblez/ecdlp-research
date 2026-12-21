"""Independent nested fixed-size checks of first additive-relation arrivals."""

import itertools
import json
import math
import random
import time
from fractions import Fraction

PRIMES = (1009, 5003, 10007, 50021, 99901)
TIMES = (1.5, 2.0, 2.5)
ORDERS = 3000


def is_prime(n):
    if n < 2:
        return False
    for d in range(2,math.isqrt(n)+1):
        if n%d==0:
            return False
    return True


def orbit(x, r):
    z = x % r
    return min(z, r-z)


def relation_count(labels, r):
    chosen = set(labels)
    count = 0
    for a,b,c in itertools.combinations(sorted(chosen),3):
        fourth = set()
        for sa in (-1,1):
            for sb in (-1,1):
                fourth.add(orbit(c+sa*a+sb*b,r))
        count += sum(d in chosen and d>c for d in fourth)
    return count


def slow_count(labels,r):
    count=0
    for four in itertools.combinations(sorted(labels),4):
        if any(sum(s*x for s,x in zip(signs,four))%r==0
               for signs in itertools.product((-1,1),repeat=4)):
            count+=1
    return count


def falling(x,k):
    out=1
    for j in range(k):
        out*=x-j
    return out


def run():
    started=time.monotonic()
    entries=[]
    for r in PRIMES:
        assert is_prime(r)
        H=(r-1)//2
        ambient=(r-1)*(r-5)*(r-7)//48
        sizes=[math.floor(t*r**0.25/2) for t in TIMES]
        assert 4<=sizes[0]<sizes[1]<sizes[2]<H
        sums=[0,0,0]
        zero=[0,0,0]
        increments=[0,0,0]
        rng=random.Random(3790_20261221+r)
        for j in range(ORDERS):
            order=rng.sample(range(1,H+1),sizes[-1])
            counts=[relation_count(order[:m],r) for m in sizes]
            if j==0:
                assert counts[-1]==slow_count(order,r)
            assert 0<=counts[0]<=counts[1]<=counts[2]
            last=0
            for i,x in enumerate(counts):
                sums[i]+=x
                zero[i]+=(x==0)
                increments[i]+=x-last
                last=x
        for i,t in enumerate(TIMES):
            m=sizes[i]
            exact=Fraction(ambient*falling(m,4),falling(H,4))
            entries.append({"r":r,"t":t,"m":m,"ambient":ambient,
                            "exact_mean_num":exact.numerator,
                            "exact_mean_den":exact.denominator,
                            "exact_mean":float(exact),
                            "empirical_mean":sums[i]/ORDERS,
                            "zero_probability":zero[i]/ORDERS,
                            "increment_mean":increments[i]/ORDERS})
    out={"ok":True,"task":"T-3790","prime_count":len(PRIMES),
         "orders_per_prime":ORDERS,"times":TIMES,"entries":entries,
         "runtime_s":round(time.monotonic()-started,3),
         "no_sub_sqrt_claim":True}
    print("ECDLP_RESULT_JSON: "+json.dumps(out,separators=(",",":")))


if __name__=="__main__":
    run()
