#!/usr/bin/env python3
"""Self-contained verifier for R263_j0.3: parametric prime-sum identity 4*(p+q) = 2*(t_p-1)^2 + 2 + 6*y^2."""
import math, random

P_PALLAS = 0x40000000000000000000000000000000224698FC094CF91B992D30ED00000001
Q_VESTA  = 0x40000000000000000000000000000000224698FC0994A8DD8C46EB2100000001

def main():
    t_p = P_PALLAS + 1 - Q_VESTA
    y = math.isqrt((4 * P_PALLAS - t_p * t_p) // 3)
    assert 4 * (P_PALLAS + Q_VESTA) == 2 * (t_p - 1) ** 2 + 2 + 6 * y * y
    rng = random.Random(202604433)
    for _ in range(50):
        s = rng.randrange(1, 1 << 40)
        yv = 2 * rng.randrange(1, 1 << 40) + 1
        tp, tq = 1 + 2 * s, 1 - 2 * s
        p = (tp * tp + 3 * yv * yv) // 4
        q = (tq * tq + 3 * yv * yv) // 4
        assert 4 * (p + q) == 2 * (tp - 1) ** 2 + 2 + 6 * yv * yv
    print("PASTA_PRIME_SUM_PARAM=51/51")
    print("PASS: R263_j0.3 parametric prime-sum identity verified.")

if __name__ == "__main__":
    main()
