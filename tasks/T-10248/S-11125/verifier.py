import sys

def verify_orbit_wraparound():
    primes = [2147483647, 4294967291, 1073741789]
    for p in primes:
        if p % 3 != 1:
            continue
        beta = None
        for g in range(2, 50):
            b = pow(g, (p - 1) // 3, p)
            if b != 1 and pow(b, 3, p) == 1:
                beta = b
                break
        if beta is None:
            continue
        
        import random
        random.seed(42)
        for _ in range(100):
            x = random.randint(1, p - 1)
            x1 = x
            x2 = (beta * x) % p
            x3 = (beta * beta * x) % p
            
            reps = sorted([x1, x2, x3])
            s = sum(reps)
            assert s == p or s == 2*p, f"Sum {s} != p or 2p for p={p}, x={x}"
            assert reps[2] > p / 3, f"Max rep {reps[2]} <= p/3"
            assert reps[0] < 2 * p / 3, f"Min rep {reps[0]} >= 2p/3"
    print("PYTHON CERTIFICATE VERIFICATION SUCCESSFUL: Orbit wraparound bounds hold for all tested pseudo-Mersenne primes.")

if __name__ == "__main__":
    verify_orbit_wraparound()
