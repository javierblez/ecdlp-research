#!/usr/bin/env python3
"""T-9744 partial verifier: exact-integer LLL(delta=99/100) baseline on the
certified 48-bit curve, 2-bit MSB ECDSA HNP, m in {25,27,29,31}, 20 trials/cell,
plus 20 unbiased ell=0 controls at m=31. Pure stdlib, deterministic, flat JSON.

This cycle's DeepLLL insertion arm was NOT completed/verified, so the script
measures the standard-LLL baseline only and the submission is INCONCLUSIVE for
the DeepLLL-vs-LLL +15pp hypothesis. All ECDSA, recovery, and LLL postconditions
are verified exactly; violations must be 0.
"""
import json, math, sys, time
from reference_t9512 import (certify_48bit_curve, build_hnp_kannan_basis,
    recover_key_from_reduced, ecdsa_sign, ecdsa_verify, de_weger_lll,
    ec_mul_unreduced)
from proto_deep2 import r, G, p

SEED = 9744
TRIALS = 20
MS = (25, 27, 29, 31)
ELL = 2
CTRL_M = 31

def main():
    t0 = time.perf_counter()
    rng = __import__('random').Random(SEED)
    violations = 0
    p, b, r2, G2 = certify_48bit_curve()
    assert p == p and r2 == r and G2 == G
    assert p.bit_length() == 48 and r.bit_length() == 48 and r > (1 << 47)
    # explicit unreduced curve certification
    assert ec_mul_unreduced(r, G, p) is None
    assert ec_mul_unreduced(r - 1, G, p) == (G[0], (-G[1]) % p)

    lll_runs = 0; lll_ok = 0; sigs_ok = 0; keys_ok = 0
    rates = {}
    for m in MS:
        hits = 0
        for _ in range(TRIALS):
            d_true = rng.randrange(2, r - 1)
            Q = ec_mul_unreduced(d_true, G, p)
            sigs = []
            while len(sigs) < m:
                h = rng.randrange(1, r)
                k = rng.randrange(1, r >> ELL)
                sig = ecdsa_sign(d_true, h, k, G, r, p)
                if sig is not None:
                    sigs.append((h, sig[0], sig[1]))
            for h, rs, ss in sigs:
                if ecdsa_verify(Q, h, rs, ss, G, r, p):
                    sigs_ok += 1
                else:
                    violations += 1
            basis, W = build_hnp_kannan_basis(sigs, ELL, r)
            red, ok_lll, _sw = de_weger_lll(basis, 99, 100, 0.992)
            lll_runs += 1
            if ok_lll: lll_ok += 1
            else: violations += 1
            rec = recover_key_from_reduced(red, m, W, r, G, Q, p)
            if rec is not None:
                if rec != d_true:
                    violations += 1
                else:
                    good = True
                    for h, rs, ss in sigs:
                        k_rec = (pow(ss, -1, r) * (h + rs * rec)) % r
                        if not (0 < k_rec < (r >> ELL)):
                            good = False; break
                    if good:
                        keys_ok += 1; hits += 1
                    else:
                        violations += 1
        rates[m] = hits / TRIALS
        print(f"ell={ELL} m={m}: {hits}/{TRIALS} ({100*rates[m]:.1f}%)", flush=True)

    # unbiased ell=0 control at m=31
    ctrl_hits = 0
    for _ in range(TRIALS):
        d_true = rng.randrange(2, r - 1)
        Q = ec_mul_unreduced(d_true, G, p)
        sigs = []
        while len(sigs) < CTRL_M:
            h = rng.randrange(1, r)
            k = rng.randrange(1, r)
            sig = ecdsa_sign(d_true, h, k, G, r, p)
            if sig is not None:
                sigs.append((h, sig[0], sig[1]))
        for h, rs, ss in sigs:
            if ecdsa_verify(Q, h, rs, ss, G, r, p):
                sigs_ok += 1
            else:
                violations += 1
        basis, W = build_hnp_kannan_basis(sigs, 0, r)
        red, ok_lll, _sw = de_weger_lll(basis, 99, 100, 0.992)
        lll_runs += 1
        if ok_lll: lll_ok += 1
        else: violations += 1
        rec = recover_key_from_reduced(red, CTRL_M, W, r, G, Q, p)
        if rec is not None:
            ctrl_hits += 1
    print(f"control ell=0 m={CTRL_M}: {ctrl_hits}/{TRIALS} (must be 0)", flush=True)

    elapsed = time.perf_counter() - t0
    result = {
        "ok": (violations == 0 and lll_ok == lll_runs and ctrl_hits == 0),
        "seed": SEED, "prime_p": p, "curve_b": b, "order_r": r,
        "order_bits": r.bit_length(), "trials_per_cell": TRIALS,
        "ell": ELL, "m_values": list(MS), "ctrl_m": CTRL_M,
        "lll_runs": lll_runs, "lll_postcond_ok": lll_ok,
        "ecdsa_sigs_verified": sigs_ok, "recovered_keys_verified": keys_ok,
        "ctrl_recoveries": ctrl_hits, "violations": violations,
        "elapsed_s": round(elapsed, 3),
        "status": "INCONCLUSIVE_DEEPLLM_NOT_RUN",
    }
    for m in MS:
        result[f"rate_d99_ell2_m{m}"] = round(rates[m], 4)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    sys.exit(0 if result["ok"] else 1)

if __name__ == "__main__":
    main()
