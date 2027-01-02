#!/usr/bin/env python3
"""Independent arithmetic verifier for ECDLP.R1146.H1.

For every natural-number tuple satisfying the task hypotheses, check the three
Cheon conclusions.  Pure stdlib, deterministic, no Lean needed.
"""
import json
import random

SEED = 1146


def nat_sub_one(x):
    """Nat subtraction x - 1 (saturating at zero)."""
    return x - 1 if x >= 1 else 0


def evaluate(r, d, q, c, W1, W2, Wc):
    """Return (valid, violations) for one tuple.

    Nat subtraction r-1 is used for the left-hand sides.
    """
    rn = nat_sub_one(r)
    violations = []
    valid = True
    if rn != d * q:
        valid = False
    if not (q <= c * W1 * W1):
        valid = False
    if not (d <= c * W2 * W2):
        valid = False
    if not (W1 + W2 <= Wc):
        valid = False
    if not valid:
        return False, []
    # Hypotheses hold; check the three conclusions.
    if not (rn <= c * d * W1 * W1):
        violations.append("bound1")
    if not (rn <= c * c * W1 * W1 * W2 * W2):
        violations.append("bound2")
    if not (16 * rn <= c * c * Wc * Wc * Wc * Wc):
        violations.append("bound3")
    return True, violations


def exhaustive(N=13):
    """Exhaustive over r,d,q,c,W1,W2 in [0,N); Wc = W1+W2 (minimal Wc).

    Since the third conclusion is monotone in Wc and the hypothesis only
    requires Wc >= W1+W2, checking the minimal Wc suffices for all larger Wc.
    """
    valid = 0
    skipped_hyp = 0
    violations = 0
    examples = []
    for r in range(N):
        for d in range(N):
            for q in range(N):
                for c in range(N):
                    for W1 in range(N):
                        for W2 in range(N):
                            Wc = W1 + W2
                            ok, bad = evaluate(r, d, q, c, W1, W2, Wc)
                            if not ok:
                                # Not a valid hypothesis tuple; skip.
                                skipped_hyp += 1
                                continue
                            valid += 1
                            if bad:
                                violations += 1
                                if len(examples) < 10:
                                    examples.append((r, d, q, c, W1, W2, Wc, bad))
    return valid, skipped_hyp, violations, examples


def amgm_check(N=200):
    """Check 4*a*b <= (a+b)^2 used by the Lean proof."""
    bad = 0
    for a in range(N):
        for b in range(N):
            if not (4 * a * b <= (a + b) ** 2):
                bad += 1
    return bad


def randomized(trials=20000, max_bits=128):
    """Random valid tuples with large bounds plus explicit edge cases."""
    rng = random.Random(SEED)
    valid = 0
    violations = 0
    examples = []

    # 1) random r,d,q,c,W1,W2,Wc, keeping those that satisfy the hypotheses.
    for _ in range(trials):
        r = rng.getrandbits(rng.randint(1, max_bits))
        d = rng.getrandbits(rng.randint(1, max_bits))
        q = rng.getrandbits(rng.randint(1, max_bits))
        c = rng.getrandbits(rng.randint(1, 64))
        W1 = rng.getrandbits(rng.randint(0, 64))
        W2 = rng.getrandbits(rng.randint(0, 64))
        Wc = rng.getrandbits(rng.randint(0, 64))
        ok, bad = evaluate(r, d, q, c, W1, W2, Wc)
        if not ok:
            continue
        valid += 1
        if bad:
            violations += 1
            if len(examples) < 10:
                examples.append((r, d, q, c, W1, W2, Wc, bad))

    # 2) constructed valid tuples: choose c,W1,W2,q,d with q<=c*W1^2 and
    #    d<=c*W2^2, then set r=d*q+1 (so r-1=d*q exactly).  This guarantees
    #    every hypothesis and exercises large 128-256 bit values.
    for _ in range(trials):
        W1 = rng.getrandbits(rng.randint(0, 128))
        W2 = rng.getrandbits(rng.randint(0, 128))
        c = rng.getrandbits(rng.randint(1, 128))
        q = rng.randint(0, c * W1 * W1)
        d = rng.randint(0, c * W2 * W2)
        r = d * q + 1
        Wc = W1 + W2 + rng.choice([0, 0, 1, 2, 10 ** rng.randint(0, 32)])
        ok, bad = evaluate(r, d, q, c, W1, W2, Wc)
        valid += 1
        if bad:
            violations += 1
            if len(examples) < 10:
                examples.append((r, d, q, c, W1, W2, Wc, bad))

    # 3) tight family: q=c*W1^2 and d=c*W2^2, so r-1=c^2*W1^2*W2^2.
    for _ in range(trials // 4):
        W1 = rng.getrandbits(rng.randint(0, 128))
        W2 = rng.getrandbits(rng.randint(0, 128))
        c = rng.getrandbits(rng.randint(1, 128))
        q = c * W1 * W1
        d = c * W2 * W2
        r = d * q + 1
        Wc = W1 + W2
        ok, bad = evaluate(r, d, q, c, W1, W2, Wc)
        valid += 1
        if bad:
            violations += 1
            if len(examples) < 10:
                examples.append((r, d, q, c, W1, W2, Wc, bad))

    # 4) explicit edge cases (only hypothesis-valid ones count).
    edges = [
        (0, 0, 0, 0, 0, 0, 0),
        (0, 0, 0, 5, 3, 4, 7),
        (1, 0, 0, 0, 0, 0, 0),
        (1, 1, 0, 0, 0, 0, 0),
        (1, 1, 0, 1, 0, 0, 0),
        (2, 1, 1, 1, 1, 1, 2),
        (2, 2, 0, 1, 1, 1, 2),
        (100, 1, 99, 1, 1, 1, 2),
        (100, 99, 1, 1, 1, 1, 2),
        (10**30, 10**15, 10**15, 3, 10**6, 10**6, 10**6 + 10**6),
        (10**100, 10**50, 10**50, 7, 10**30, 10**30, 2 * 10**30),
        (5, 0, 0, 0, 0, 0, 100),
        (0, 0, 1, 1, 0, 0, 0),
        (1, 1, 1, 1, 0, 0, 0),
        (10**18, 10**9, 10**9, 2, 10**9, 10**9, 2 * 10**9),
    ]
    for e in edges:
        ok, bad = evaluate(*e)
        if not ok:
            continue
        valid += 1
        if bad:
            violations += 1
            examples.append((e, bad))
    return valid, violations, examples


def main():
    ex_valid, ex_skip, ex_viol, ex_examples = exhaustive(13)
    amgm_bad = amgm_check(200)
    rnd_valid, rnd_viol, rnd_examples = randomized()

    checks = ex_valid + rnd_valid
    violations = ex_viol + rnd_viol
    ok = (violations == 0 and amgm_bad == 0)
    result = {
        "ok": ok,
        "task": "T-11246",
        "theorem": "ECDLP.R1146.H1",
        "exhaustive_valid_checks": ex_valid,
        "exhaustive_hypothesis_invalid_skipped": ex_skip,
        "exhaustive_violations": ex_viol,
        "randomized_valid_checks": rnd_valid,
        "randomized_violations": rnd_viol,
        "total_valid_checks": checks,
        "total_violations": violations,
        "amgm_checks": 200 * 200,
        "amgm_violations": amgm_bad,
        "examples": ex_examples + rnd_examples,
        "note": "All hypothesis-valid tuples satisfy Nat subtraction r-1, "
                "r-1=d*q, q<=c*W1^2, d<=c*W2^2, W1+W2<=Wc and the three "
                "Cheon bounds.",
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()