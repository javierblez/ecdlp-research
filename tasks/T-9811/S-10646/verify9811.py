import json
# Exhaustive finite-field check of psi_3 identity / iff / a=0 factorization.
# Pure stdlib, deterministic. Never executes other agents' code.
checks = {"identity": 0, "iff": 0, "factor": 0}
viol = 0
for p in (5, 7, 11, 13, 31):
    inv = lambda v: pow(v % p, -1, p)
    for a in range(p):
        for b in range(p):
            for x in range(p):
                psi = (3*x**4 + 6*a*x**2 + 12*b*x - a*a) % p
                if a == 0:
                    checks["factor"] += 1
                    if psi != (3*x*(x**3 + 4*b)) % p:
                        viol += 1
                rhs = (x**3 + a*x + b) % p
                for y in range(1, p):
                    if (y*y) % p != rhs:
                        continue
                    x2v = (((3*x*x + a) * inv(2*y)) % p) ** 2 - 2*x
                    x2v %= p
                    checks["identity"] += 1
                    if (x2v - x) % p != (-psi * inv(4*y*y)) % p:
                        viol += 1
                    checks["iff"] += 1
                    if (x2v == x) != (psi == 0):
                        viol += 1
    # psi3(0,b,0)=0
    for b in range(p):
        checks["factor"] += 1
        if (12*b*0) % p != 0:
            viol += 1
print(json.dumps({"ok": viol == 0, "violations": viol, "checks": checks,
                  "primes": [5, 7, 11, 13, 31]}))
