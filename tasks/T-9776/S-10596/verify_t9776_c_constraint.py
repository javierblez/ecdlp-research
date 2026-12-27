#!/usr/bin/env python3
"""
T-9776 verifier: Pseudo-Mersenne c-constraint analysis (pure stdlib).

Verifies, for k in {24, 28, 32}, the necessary conditions on the sparse
modulus parameter c in p = 2^k - c for the Eisenstein-integer eigenvalue
lambda (lambda^2 + lambda + 1 = 0 mod r) of a j=0 CM curve:

  C1 (c mod 3): p = 1 mod 3 (needed for beta in F_p)  <=>  c == 2^k - 1 (mod 3).
  C2: Frobenius norm: 4 p = t^2 + 3 v^2  (Cornacchia, disc -3).
  C3: prime subgroup order r = p + 1 - tr for a CM trace tr, with r == 1 mod 3
      (needed for lambda to exist mod r); equivalently tr == 1 mod 3.
  C4 (lambda norm): lambda^2 + lambda + 1 == 0 (mod r), hence
      N(lambda) = lambda * lambda_bar == 1 (mod r) and ord_r(lambda) = 3.
  C5 (modulus link): 2^k == c + tr - 1 (mod r), i.e. r | (2^k - c - tr + 1).

Each k instance is found by scanning small c (c << p, pseudo-Mersenne) and is
re-verified independently. Last stdout line is a compact JSON object.
"""
import json
import math


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli(n, p):
    if n % p == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        tmp = t * t % p
        while tmp != 1:
            i += 1
            tmp = tmp * tmp % p
        b = c
        for _ in range(m - i - 1):
            b = b * b % p
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i


def cube_root_unity(p):
    """Return beta in F_p with beta^2 + beta + 1 = 0 (p == 1 mod 3)."""
    s3 = tonelli((-3) % p, p)
    if s3 is None:
        return None
    inv2 = (p + 1) // 2
    return ((s3 - 1) * inv2) % p


def cornacchia_4p_3v2(p):
    """Solve 4 p = t^2 + 3 v^2 by scanning v (robust for p ~ 2^32)."""
    target = 4 * p
    maxv = math.isqrt(target // 3)
    for v in range(0, maxv + 1):
        rem = target - 3 * v * v
        t = math.isqrt(rem)
        if t * t == rem:
            return t, v
    return None


def find_instance(k):
    """Find a small c and a prime-order j=0 CM instance for p = 2^k - c."""
    pk = 1 << k
    # c == 2^k - 1 (mod 3): k even -> c == 0 mod 3; k odd -> c == 1 mod 3
    cstart = 0 if k % 2 == 0 else 1
    c = 3 if cstart == 0 else 1
    cap = pk // 64  # keep c small relative to p (pseudo-Mersenne)
    while c < cap:
        p = pk - c
        if p <= 3 or not is_prime(p) or p % 3 != 1:
            c += 3
            continue
        cv = cornacchia_4p_3v2(p)
        if cv is None:
            c += 3
            continue
        t, v = cv
        traces = [
            t, -t,
            (t + 3 * v) // 2, -(t + 3 * v) // 2,
            (t - 3 * v) // 2, -(t - 3 * v) // 2,
        ]
        for tr in traces:
            if tr % 3 != 1:  # so r = p+1-tr == 1 mod 3
                continue
            r = p + 1 - tr
            if r > 3 and is_prime(r):
                return dict(k=k, c=c, p=p, pk=pk, t=t, v=v, tr=tr, r=r)
        c += 3
    return None


def verify(k):
    inst = find_instance(k)
    if inst is None:
        return dict(k=k, ok=False, error="no instance found")
    c, p, pk = inst["c"], inst["p"], inst["pk"]
    t, v, tr, r = inst["t"], inst["v"], inst["tr"], inst["r"]

    beta = cube_root_unity(p)
    lam = cube_root_unity(r)

    res_lam = (lam * lam + lam + 1) % r                # expect 0
    norm_lam = (-lam - lam * lam) % r                  # lambda * lambda_bar, expect 1
    # order of lambda mod r
    ord_lam, x = 1, lam % r
    while x != 1 % r:
        x = x * lam % r
        ord_lam += 1
        if ord_lam > r + 2:
            ord_lam = -1
            break
    link = (pk % r) == ((c + tr - 1) % r)              # 2^k == c + tr - 1 (mod r)

    ok = (beta is not None and (beta * beta + beta + 1) % p == 0
          and t * t + 3 * v * v == 4 * p
          and p % 3 == 1 and r % 3 == 1
          and res_lam == 0 and norm_lam == 1 and ord_lam == 3 and link)

    return dict(
        k=k, c=c, p=p, beta=beta, t=t, v=v, tr=tr, r=r,
        lambda_mod_r=lam, lambda_sq_plus_lam_plus_1_mod_r=res_lam,
        norm_lambda_mod_r=norm_lam, ord_r_lambda=ord_lam,
        pow2k_mod_r=pk % r, c_plus_tr_minus_1_mod_r=(c + tr - 1) % r,
        link_2k_eq_c_tr_1_mod_r=link, p_mod_3=p % 3, r_mod_3=r % 3,
        ok=bool(ok),
    )


def main():
    results = [verify(k) for k in (24, 28, 32)]
    ok_all = all(r["ok"] for r in results)
    print("T-9776 pseudo-Mersenne c-constraint analysis (k = 24, 28, 32)")
    print("=" * 60)
    for r in results:
        if not r["ok"]:
            print(f"k={r['k']}: FAIL ({r.get('error', 'constraints')})")
            continue
        print(f"k={r['k']}: c={r['c']}  p=2^{r['k']}-{r['c']}={r['p']}  p%3={r['p_mod_3']}")
        print(f"    Cornacchia t={r['t']} v={r['v']}   4p=t^2+3v^2: {r['t']*r['t']+3*r['v']*r['v']==4*r['p']}")
        print(f"    trace tr={r['tr']}   r=p+1-tr={r['r']}   r%3={r['r_mod_3']}")
        print(f"    beta(mod p)={r['beta']}   lambda(mod r)={r['lambda_mod_r']}")
        print(f"    lambda^2+lambda+1 mod r = {r['lambda_sq_plus_lam_plus_1_mod_r']} (expect 0)")
        print(f"    N(lambda) mod r = {r['norm_lambda_mod_r']} (expect 1),  ord_r(lambda) = {r['ord_r_lambda']} (expect 3)")
        print(f"    2^k mod r = {r['pow2k_mod_r']}   c+tr-1 mod r = {r['c_plus_tr_minus_1_mod_r']}   link: {r['link_2k_eq_c_tr_1_mod_r']}")
    print()
    print("OVERALL:", "PASS" if ok_all else "FAIL")
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": bool(ok_all), "k": [24, 28, 32]}))


if __name__ == "__main__":
    main()
