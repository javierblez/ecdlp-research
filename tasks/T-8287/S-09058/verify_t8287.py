#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8287 (ECDLP.R363.H3):
w-NAF inductive value range bound and total-additions benchmark across
w in {2,3,4,5,6} for 256-bit and 384-bit scalars.

Part 1 (Lean companion range bound spot check): for H = 2^(w-1) and
deterministic digit sequences d_i in [-(H-1), H-1], verifies by direct
induction-style accumulation |binVal(d,k)| <= (H-1)*(2^k-1) and verifies
the extremal all-(H-1) sequence attains equality.

Part 2 (deterministic additions benchmark): for 500 SHA-256-generated
scalars at each bit width in {256, 384} and each w in {2,3,4,5,6}:
  * recodes each scalar in width-w NAF (digits 0 or odd |d| < 2^(w-1));
  * verifies exact reconstruction and left-to-right evaluation matches
    the scalar using a symbolic additive group;
  * counts precomputation group additions using the straightforward
    sequential odd-multiple table construction: compute [2]P,...,[M]P
    by repeated addition of P up to M = 2^(w-1)-1, requiring M-1
    additions (2^(w-1)-2; table entries [d]P for odd d <= M);
  * counts evaluation doublings and nonzero-digit additions;
  * reports mean total group operations = precomp + eval_doublings +
    eval_additions and identifies the optimal window width w.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Scalar arithmetic only;
no o(sqrt(r)) general ECDLP or cryptographic security claim.
"""
import hashlib
import json

NUM_SCALARS = 500
BIT_WIDTHS = (256, 384)
WIDTHS = (2, 3, 4, 5, 6)


def wnaf_digits(k, w):
    """LSB-first width-w NAF: digits 0 or odd with |d| < 2^(w-1)."""
    digits = []
    bound = 1 << w
    half = 1 << (w - 1)
    while k > 0:
        if k & 1:
            d = k % bound
            if d >= half:
                d -= bound
            digits.append(d)
            k -= d
        else:
            digits.append(0)
        k >>= 1
    return digits


def digits_value(digits):
    return sum(d << i for i, d in enumerate(digits))


def det_scalar(bits, idx):
    """Deterministic full-width odd scalar with top bit set."""
    chunks = []
    nbytes = (bits + 7) // 8
    counter = 0
    while len(chunks) * 32 < nbytes:
        label = f"T-8287:bench:{bits}:{idx}:{counter}".encode("ascii")
        chunks.append(hashlib.sha256(label).digest())
        counter += 1
    raw = b"".join(chunks)
    k = int.from_bytes(raw, "big") & ((1 << bits) - 1)
    k |= (1 << (bits - 1)) | 1
    return k


def sequential_precomp_additions(w):
    """Straightforward table construction: repeated addition of P computes
    [2]P,...,[M]P where M = 2^(w-1)-1, costing M-1 = 2^(w-1)-2 additions."""
    if w == 2:
        return 0
    max_odd = (1 << (w - 1)) - 1
    count = 0
    cur = 1  # symbolic multiple [1]P
    for j in range(2, max_odd + 1):
        cur += 1  # one group addition: [j]P = [j-1]P + P
        count += 1
    return count


def eval_wnaf_symbolic(k, digits, w):
    """Left-to-right evaluation in a symbolic additive group; returns
    (value, doublings, nonzero_digit_additions)."""
    additions = 0
    doublings = 0
    acc = None
    for d in reversed(digits):
        if acc is not None:
            acc = acc * 2
            doublings += 1
        if d != 0:
            if acc is None:
                acc = d
            else:
                acc += d
                additions += 1
    return (0 if acc is None else acc), doublings, additions


def main():
    violations = 0
    out = {
        "task_id": "T-8287",
        "theorem": "ECDLP.R363.H3",
        "precomp_model": "sequential_table_2^(w-1)-2_additions",
        "scalars_per_width": NUM_SCALARS,
        "named_curve_required_by_task": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    # Part 1: range-bound spot checks (induction accumulation) over w=2..6.
    range_checks_ok = 0
    range_checks_total = 0
    for w in WIDTHS:
        H = 1 << (w - 1)
        R = H - 1
        for idx in range(20):
            kdigits = 1 + (idx % 16)
            digits = []
            acc = 0
            for i in range(kdigits):
                h = hashlib.sha256(f"T-8287:range:{w}:{idx}:{i}".encode("ascii")).digest()
                v = int.from_bytes(h[:8], "big") % (2 * R + 1) - R
                digits.append(v)
                acc += v << i
                rhs = R * ((1 << (i + 1)) - 1)
                range_checks_total += 1
                if abs(acc) <= rhs:
                    range_checks_ok += 1
                else:
                    violations += 1
        # Extremal all-(H-1) sequence attains the bound exactly.
        kdigits = 16
        acc = sum(R << i for i in range(kdigits))
        if acc == R * ((1 << kdigits) - 1):
            range_checks_ok += 1
        else:
            violations += 1
        range_checks_total += 1
    out["range_bound_checks_ok"] = range_checks_ok
    out["range_bound_checks_total"] = range_checks_total

    scalars = {
        bits: [det_scalar(bits, i) for i in range(NUM_SCALARS)]
        for bits in BIT_WIDTHS
    }

    for bits in BIT_WIDTHS:
        totals = []
        for w in WIDTHS:
            precomp = sequential_precomp_additions(w)
            nnz_sum = 0
            dbl_sum = 0
            add_sum = 0
            matches = 0
            half = 1 << (w - 1)
            for k in scalars[bits]:
                digits = wnaf_digits(k, w)
                ok_digits = all(
                    d == 0 or (d % 2 != 0 and -(half - 1) <= d <= half - 1)
                    for d in digits
                )
                val = digits_value(digits)
                eval_val, dbls, adds = eval_wnaf_symbolic(k, digits, w)
                nnz = sum(1 for d in digits if d != 0)
                if ok_digits and val == k and eval_val == k:
                    matches += 1
                else:
                    violations += 1
                nnz_sum += nnz
                dbl_sum += dbls
                add_sum += adds
            mean_nnz = nnz_sum / NUM_SCALARS
            mean_dbl = dbl_sum / NUM_SCALARS
            mean_add = add_sum / NUM_SCALARS
            total_mean = precomp + mean_dbl + mean_add
            totals.append((total_mean, w))
            pfx = f"w{w}_{bits}_"
            out[pfx + "precomp_additions"] = precomp
            out[pfx + "recoded_scalars_ok"] = matches
            out[pfx + "mean_nonzero_digits"] = round(mean_nnz, 4)
            out[pfx + "mean_eval_doublings"] = round(mean_dbl, 4)
            out[pfx + "mean_eval_additions"] = round(mean_add, 4)
            out[pfx + "total_group_ops_mean"] = round(total_mean, 4)
            out[pfx + "theoretical_density"] = round(1.0 / (w + 1), 4)
        best_total, best_w = min(totals)
        out[f"optimal_w_{bits}"] = best_w
        out[f"optimal_total_group_ops_{bits}"] = round(best_total, 4)

    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and range_checks_ok == range_checks_total
        and all(
            out[f"w{w}_{bits}_recoded_scalars_ok"] == NUM_SCALARS
            for bits in BIT_WIDTHS
            for w in WIDTHS
        )
        and out["optimal_w_256"] == 5
        and out["optimal_w_384"] == 5
    )
    print("T-8287 w-NAF range bound and total-additions benchmark: 256-bit and 384-bit scalars, w=2..6.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
