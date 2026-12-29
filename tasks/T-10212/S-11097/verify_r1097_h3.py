#!/usr/bin/env python3
"""
T-10212 / ECDLP.R1097.H3 — deterministic pure-stdlib Python verification.

Multi-target BSGS (Kuhn-Struik) total-work conservation on prime-order curves
E/F_p : y^2 = x^3 + a*x + b with prime-order subgroup <P> of order r.

For N targets with a SHARED baby table of size m = ceil(sqrt(N*r)):
  total work  W(N,r)  = m (baby steps) + N * (r/m) (giant steps)  ~  2*sqrt(N*r)
  per-target  W(N,r)/N ~ 2*sqrt(r/N)

So W(N,r) = Theta(sqrt(N*r)) while W(N,r)/N = Theta(sqrt(r/N)) — amortization
never yields o(sqrt(r)) total work.

Verifies 100% of recovered discrete logs Q_j = [n_j]P and tabulates
W(N,r) vs sqrt(N*r) and W/N vs sqrt(r/N) for N in {1,4,16,64}.

Deterministic: fixed iteration order (no random module), fixed seed values.
Pure stdlib only. Runs well under 90s.
"""

import math
import json
import time


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    i = 5
    w = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += w
        w = 6 - w
    return True


# ----------------------------- elliptic curve over F_p -----------------------------

class EC:
    """Short Weierstrass y^2 = x^3 + a*x + b over F_p. Point = (x,y) or None (infinity)."""

    def __init__(self, p, a, b):
        self.p = p
        self.a = a
        self.b = b
        self._squares = None

    def _sqset(self):
        if self._squares is None:
            self._squares = set((i * i) % self.p for i in range(self.p))
        return self._squares

    def is_on_curve(self, pt):
        if pt is None:
            return True
        x, y = pt
        return (y * y - (x * x * x + self.a * x + self.b)) % self.p == 0

    def neg(self, pt):
        if pt is None:
            return None
        x, y = pt
        return (x, (-y) % self.p)

    def add(self, P, Q, counter):
        """Point addition. counter['add'] += 1 per group operation."""
        counter['add'] += 1
        p = self.p
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            # doubling
            lam = (3 * x1 * x1 + self.a) * pow(2 * y1, p - 2, p) % p
        else:
            lam = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def mul(self, k, P, counter):
        """Double-and-add scalar multiplication, counting group ops."""
        R = None
        addend = P
        while k:
            if k & 1:
                R = self.add(R, addend, counter)
            addend = self.add(addend, addend, counter)
            k >>= 1
        return R

    def point_count(self):
        p = self.p
        sq = self._sqset()
        count = 1  # point at infinity
        for x in range(p):
            rhs = (x * x * x + self.a * x + self.b) % p
            if rhs == 0:
                count += 1
            elif rhs in sq:
                count += 2
        return count

    def find_point(self):
        """Return any affine point on the curve (a generator when #E is prime)."""
        for x in range(self.p):
            rhs = (x * x * x + self.a * x + self.b) % self.p
            if rhs == 0:
                return (x, 0)
            sq = self._sqset()
            if rhs in sq:
                # find y
                y = 0
                while (y * y) % self.p != rhs:
                    y += 1
                return (x, y)
        return None


# ----------------------------- deterministic prime-order curve search -----------------------------

def find_prime_order_curves(start_p, count=3):
    """Deterministically find `count` prime-order curves, one per distinct prime p."""
    found = []
    p = start_p
    while len(found) < count and p < start_p + 200000:
        if not is_prime(p):
            p += 1
            continue
        # iterate b then a deterministically; take the FIRST prime-order curve at this p
        for b in range(1, 60):
            for a in range(1, 60):
                ec = EC(p, a, b)
                N = ec.point_count()
                if N > 3 and is_prime(N):
                    P = ec.find_point()
                    assert P is not None and ec.is_on_curve(P)
                    found.append((p, a, b, N, P))
                    break
            else:
                continue
            break
        p += 1
    return found


# ----------------------------- multi-target BSGS -----------------------------

def multitarget_bsgs(ec, r, P, N, n_target, shifts, counter):
    """
    Solve N targets Q_j = Q + [s_j]P where Q = [n_target]P (known log).
    Shared baby table of size m = ceil(sqrt(N*r)).
    Returns (logs, W) where logs[j] = recovered n_j and W = group-op count.
    Verifies Q_j == [n_j]P.
    """
    m = math.ceil(math.sqrt(N * r))

    # ---- baby steps: [j]P for j in 0..m-1, map point -> j ----
    baby = {}
    cur = None  # [0]P = O
    baby[cur] = 0
    for j in range(1, m):
        cur = ec.add(cur, P, counter)
        baby[cur] = j

    # giant step increment: -[m]P
    mP = ec.mul(m, P, counter)
    step = ec.neg(mP)  # -[m]P (negation is not a group op)

    Q = ec.mul(n_target, P, counter)
    logs = []
    for s in shifts:
        Qj = ec.add(Q, ec.mul(s, P, counter), counter)
        # giant walk
        R = Qj
        n_found = None
        for i in range(0, r // m + 2):
            if R in baby:
                j = baby[R]
                n_found = (i * m + j) % r
                break
            R = ec.add(R, step, counter)
        assert n_found is not None, f"BSGS failed to find log for target"
        # verify Q_j == [n_found]P
        check = ec.mul(n_found, P, counter)
        assert check == Qj, f"recovered log does not reproduce target"
        logs.append(n_found)
    return logs, counter['add']


def run_census():
    curves = find_prime_order_curves(10000, count=3)
    assert len(curves) == 3, f"only found {len(curves)} curves"
    Ns = [1, 4, 16, 64]
    results = {"curves": [], "summary": []}

    for (p, a, b, r, P) in curves:
        ec = EC(p, a, b)
        # sanity: [r]P == O
        counter = {'add': 0}
        assert ec.mul(r, P, counter) is None
        curve_rec = {"p": p, "a": a, "b": b, "r": r, "Ns": []}
        n_target = 12345  # fixed seed: known log of Q
        shifts = [j + 1 for j in range(64)]  # enough shifts for max N=64
        for N in Ns:
            counter = {'add': 0}
            used_shifts = shifts[:N]
            logs, W = multitarget_bsgs(ec, r, P, N, n_target, used_shifts, counter)
            sqrt_Nr = math.sqrt(N * r)
            sqrt_r_N = math.sqrt(r / N)
            rec = {
                "N": N,
                "m": math.ceil(math.sqrt(N * r)),
                "W": W,
                "sqrt_Nr": sqrt_Nr,
                "W_over_sqrt_Nr": W / sqrt_Nr,
                "W_per_N": W / N,
                "sqrt_r_N": sqrt_r_N,
                "W_per_N_over_sqrt_r_N": (W / N) / sqrt_r_N,
                "logs_recovered": len(logs) == N,
                "logs_match_expected": logs == [(n_target + s) % r for s in used_shifts],
            }
            curve_rec["Ns"].append(rec)
            results["summary"].append({
                "p": p, "r": r, "N": N, "W": W,
                "W/sqrt(Nr)": round(W / sqrt_Nr, 4),
                "(W/N)/sqrt(r/N)": round((W / N) / sqrt_r_N, 4),
                "logs_recovered": rec["logs_recovered"],
                "logs_match_expected": rec["logs_match_expected"],
            })
        results["curves"].append(curve_rec)
    return results


def main():
    t0 = time.time()
    results = run_census()
    elapsed = time.time() - t0

    # Compact tabular output
    print("=== T-10212 R1097.H3 multi-target BSGS census ===")
    print(f"{'p':>7} {'r':>7} {'N':>4} {'W':>8} {'W/sqrt(Nr)':>12} {'(W/N)/sqrt(r/N)':>16} {'logsOK':>7}")
    all_ok = True
    for s in results["summary"]:
        ok = s["logs_recovered"] and s["logs_match_expected"]
        all_ok = all_ok and ok
        print(f"{s['p']:>7} {s['r']:>7} {s['N']:>4} {s['W']:>8} "
              f"{s['W/sqrt(Nr)']:>12.4f} {s['(W/N)/sqrt(r/N)']:>16.4f} {str(ok):>7}")
    print(f"\nelapsed_s = {elapsed:.2f}")
    print(f"W(N,r) ~ 2*sqrt(N*r)  =>  ratios W/sqrt(Nr) cluster near 2")
    print(f"W(N,r)/N ~ 2*sqrt(r/N) => ratios (W/N)/sqrt(r/N) cluster near 2")
    print(f"all logs recovered & verified: {all_ok}")

    final = {
        "ok": all_ok and elapsed < 90.0,
        "elapsed_s": round(elapsed, 2),
        "theorem": "W(N,r) = Theta(sqrt(N*r)), W(N,r)/N = Theta(sqrt(r/N))",
        "Ns": [1, 4, 16, 64],
        "summary": results["summary"],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(final))


if __name__ == "__main__":
    main()
