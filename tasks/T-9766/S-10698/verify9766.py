import json
# Independent finite-field check of the Legendre j formula and discriminant.
checks = 0
viol = 0
for p in [5, 7, 11, 13, 17, 19, 23, 29, 31, 101, 1009]:
    for lam in range(p):
        if lam == 0 or lam == 1:
            continue
        inv3 = pow(3, -1, p); inv27 = pow(27, -1, p)
        a = (-(lam*lam - lam + 1) * inv3) % p
        b = (-((1+lam)*(2*lam-1)*(lam-2)) * inv27) % p
        disc = (4*pow(a,3,p) + 27*pow(b,2,p)) % p
        checks += 1
        if disc != (-(lam*lam*(lam-1)**2)) % p:
            viol += 1
        lhs = 1728 * (4*pow(a,3,p)) * pow(disc, -1, p) % p
        rhs = 256 * pow(lam*lam-lam+1, 3, p) * pow(lam*lam*(lam-1)**2, -1, p) % p
        checks += 1
        if lhs != rhs:
            viol += 1
print("ECDLP_RESULT_JSON: " + json.dumps({"ok": viol == 0, "checks": checks, "violations": viol}))
