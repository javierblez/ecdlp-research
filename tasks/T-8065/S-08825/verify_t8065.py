#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8065 (Blind-Schnorr.3):
End-to-end Benhamouda-Lepoint-Loss-Orru-Raykova (EUROCRYPT 2021) polynomial-time
ROS attack against parallel Blind Schnorr on a certified inline 16-bit general
prime-order curve E / F_p : y^2 = x^3 + 3x + 6 (p = 50021, r = 49613, G = (2, 22716)):
1. Certifies p and r are prime, 2^15 < r < 2^16 (so ell = 16 sessions cover [0, r-1]),
   and verifies genuinely unreduced [r]G = O and [r - 1]G = -G (no k %= r).
2. Runs 10 independent ROS attack trials against a strict BlindSchnorrOracle that keeps
   the signing key x and session nonces k_i completely private and strictly caps
   oracle signing responses at ell = 16 per run:
   - Opens ell = 16 concurrent signing sessions (receiving R_0, ..., R_15);
   - Constructs two distinct candidate challenges c_{i,0}, c_{i,1} per session and
     computes rho_i = 2^i * (c_{i,1} - c_{i,0})^-1 mod r;
   - Forms the 17th (forged) commitment R* = sum_{i=0}^{15} [rho_i]R_i on a fresh
     message m*, computes c* = H(R*, PK, m*) mod r, and extracts the binary bit vector
     b_i = ((c* - sum rho_i c_{i,0}) mod r >> i) & 1 in O(ell) polynomial time;
   - Closes all 16 oracle sessions with challenges c_{i, b_i}, unblinds 16 valid
     signatures on m_0..m_15, and constructs the 17th forged signature
     (R*, s* = sum rho_i s_i mod r) on m*;
   - Verifies all 17 signatures are distinct (distinct messages and distinct (R', s'))
     and pass standard Fiat-Shamir Schnorr verification [s']G == R' + [H(R', PK, m)]PK,
     while oracle.sign_queries == 16 strictly on 10/10 runs.

Emits flat deterministic scalar ECDLP_RESULT_JSON (with runtime_under_1s /
runtime_under_30s / runtime_ms_bucket; exact wall-clock diagnostic printed on stdout).
No general o(sqrt(r)) ECDLP claim.
"""
import hashlib
import json
import time

# --- Certified inline 16-bit general prime-order curve (j != 0, 1728, non-anomalous) ---
P = 50021
A = 3
B = 6
R = 49613
G = (2, 22716)
ELL = 16


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def ec_on_curve(Pt):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (pow(x, 3, P) + A * x + B)) % P == 0


def ec_neg(Pt):
    return None if Pt is None else (Pt[0], (-Pt[1]) % P)


def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k, Pt):
    """Unreduced binary ladder (never performs k %= R)."""
    if k == 0 or Pt is None:
        return None
    res = None
    base = Pt
    while k > 0:
        if k & 1:
            res = ec_add(res, base)
        base = ec_add(base, base)
        k >>= 1
    return res


def det_scalar(tag):
    h = int.from_bytes(hashlib.sha256(tag.encode("ascii")).digest(), "big")
    return 1 + (h % (R - 1))


def schnorr_hash(R_pt, PK_pt, msg_bytes):
    """Standard Fiat-Shamir challenge H(R || PK || msg) mod R."""
    r_bytes = b"O" if R_pt is None else f"{R_pt[0]}:{R_pt[1]}".encode("ascii")
    p_bytes = f"{PK_pt[0]}:{PK_pt[1]}".encode("ascii")
    h = hashlib.sha256(b"T-8065:schnorr:" + r_bytes + b"|" + p_bytes + b"|" + msg_bytes).digest()
    return int.from_bytes(h, "big") % R


def schnorr_verify(PK_pt, msg_bytes, sig):
    """Standard Schnorr verification: [s']G == R' + [H(R', PK, msg)]PK."""
    R_prime, s_prime = sig
    if R_prime is None or not ec_on_curve(R_prime):
        return False
    c_prime = schnorr_hash(R_prime, PK_pt, msg_bytes)
    lhs = ec_mul_unreduced(s_prime % R, G)
    rhs = ec_add(R_prime, ec_mul_unreduced(c_prime, PK_pt))
    return lhs == rhs


class BlindSchnorrOracle:
    """Concurrent Blind Schnorr signing oracle keeping sk and nonces private,
    strictly enforcing at most max_queries signing responses."""

    def __init__(self, run_tag, max_queries=ELL):
        self._sk = det_scalar(f"{run_tag}:oracle_sk")
        self.pk = ec_mul_unreduced(self._sk, G)
        self._run_tag = run_tag
        self._max_queries = max_queries
        self._nonces = {}
        self._closed = set()
        self.commit_queries = 0
        self.sign_queries = 0

    def open_session(self, sid):
        if sid in self._nonces or self.commit_queries >= self._max_queries:
            raise RuntimeError("Oracle session limit exceeded")
        k = det_scalar(f"{self._run_tag}:oracle_k:{sid}")
        self._nonces[sid] = k
        self.commit_queries += 1
        return ec_mul_unreduced(k, G)

    def respond(self, sid, c_blinded):
        if sid not in self._nonces or sid in self._closed:
            raise RuntimeError("Invalid or already-closed session")
        if self.sign_queries >= self._max_queries:
            raise RuntimeError("Oracle sign query budget exceeded")
        k = self._nonces[sid]
        self._closed.add(sid)
        self.sign_queries += 1
        return (k + (c_blinded % R) * self._sk) % R


def run_bllor_ros_attack(run_idx):
    """Execute one complete BLLOR (EUROCRYPT 2021) polynomial-time ROS attack:
    16 oracle queries -> 17 distinct valid Schnorr signatures."""
    tag = f"T-8065:run:{run_idx}"
    oracle = BlindSchnorrOracle(tag, max_queries=ELL)
    PK = oracle.pk

    # Step 1: Open ell = 16 concurrent blind-signing sessions
    R_list = [oracle.open_session(i) for i in range(ELL)]

    # Step 2: For each session i, build two candidate blindings (0 and 1) with c_{i,0} != c_{i,1}
    #         and compute rho_i = 2^i * (c_{i,1} - c_{i,0})^-1 mod R
    sessions = []
    rhos = []
    C0 = 0
    for i in range(ELL):
        msg_i = f"{tag}:msg:{i:02d}".encode("ascii")
        a0 = det_scalar(f"{tag}:s{i}:a0")
        b0 = det_scalar(f"{tag}:s{i}:b0")
        R0_p = ec_add(R_list[i], ec_add(ec_mul_unreduced(a0, G), ec_mul_unreduced(b0, PK)))
        c0_p = schnorr_hash(R0_p, PK, msg_i)
        c0 = (c0_p + b0) % R

        # Pick second blinding ensuring c1 != c0 mod R
        salt = 0
        while True:
            a1 = det_scalar(f"{tag}:s{i}:a1:{salt}")
            b1 = det_scalar(f"{tag}:s{i}:b1:{salt}")
            R1_p = ec_add(R_list[i], ec_add(ec_mul_unreduced(a1, G), ec_mul_unreduced(b1, PK)))
            c1_p = schnorr_hash(R1_p, PK, msg_i)
            c1 = (c1_p + b1) % R
            if c1 != c0:
                break
            salt += 1

        diff = (c1 - c0) % R
        rho_i = (pow(2, i, R) * pow(diff, -1, R)) % R
        rhos.append(rho_i)
        C0 = (C0 + rho_i * c0) % R
        sessions.append((msg_i, (a0, b0, R0_p, c0_p, c0), (a1, b1, R1_p, c1_p, c1)))

    # Step 3: Form 17th (forged) commitment R* = sum_i [rho_i]R_i on fresh message m*
    msg_star = f"{tag}:FORGED_MSG_17".encode("ascii")
    R_star = None
    for i in range(ELL):
        R_star = ec_add(R_star, ec_mul_unreduced(rhos[i], R_list[i]))
    c_star = schnorr_hash(R_star, PK, msg_star)

    # Step 4: O(ell) binary expansion of D = (c* - C0) mod R gives bit vector b_0..b_{15}
    D = (c_star - C0) % R
    assert 0 <= D < (1 << ELL)
    bits = [(D >> i) & 1 for i in range(ELL)]

    # Verify ROS linear equation before querying oracle
    c_lin = 0
    for i in range(ELL):
        cand = sessions[i][1 + bits[i]]
        c_lin = (c_lin + rhos[i] * cand[4]) % R
    assert c_lin == c_star

    # Step 5: Close the ell = 16 oracle sessions and extract 16 unblinded + 1 forged = 17 signatures
    all_msg_sigs = []
    s_star = 0
    for i in range(ELL):
        msg_i = sessions[i][0]
        a_b, b_b, R_p_b, c_p_b, c_b = sessions[i][1 + bits[i]]
        s_i = oracle.respond(i, c_b)
        s_prime = (s_i + a_b) % R
        all_msg_sigs.append((msg_i, (R_p_b, s_prime)))
        s_star = (s_star + rhos[i] * s_i) % R

    # Append 17th forged signature
    all_msg_sigs.append((msg_star, (R_star, s_star)))

    # Step 6: Verify all 17 signatures are distinct and valid, with exactly 16 oracle queries
    valid_count = sum(1 for (m, sig) in all_msg_sigs if schnorr_verify(PK, m, sig))
    distinct_msgs = len({m for (m, _) in all_msg_sigs})
    distinct_sigs = len({sig for (_, sig) in all_msg_sigs})
    forged_valid = schnorr_verify(PK, msg_star, (R_star, s_star))

    ok_run = (
        oracle.commit_queries == ELL
        and oracle.sign_queries == ELL
        and valid_count == ELL + 1
        and distinct_msgs == ELL + 1
        and distinct_sigs == ELL + 1
        and forged_valid
    )
    return ok_run, oracle.sign_queries, valid_count


def main():
    t0 = time.perf_counter()
    violations = 0

    # Certify inline 16-bit prime-order curve (unreduced [r]G = O, [r-1]G = -G)
    p_prime = is_prime(P)
    r_prime = is_prime(R)
    curve_ok = (
        p_prime
        and r_prime
        and (1 << 15) < R < (1 << 16)
        and ec_on_curve(G)
        and ec_mul_unreduced(R, G) is None
        and ec_mul_unreduced(R - 1, G) == ec_neg(G)
    )
    if not curve_ok:
        violations += 1

    trials = 10
    runs_succeeded = 0
    total_oracle_queries = 0
    total_valid_sigs = 0
    for run_idx in range(trials):
        ok_run, q_cnt, s_cnt = run_bllor_ros_attack(run_idx)
        total_oracle_queries += q_cnt
        total_valid_sigs += s_cnt
        if ok_run:
            runs_succeeded += 1
        else:
            violations += 1

    elapsed = time.perf_counter() - t0
    if elapsed >= 30.0:
        violations += 1

    res = {
        "curve_a": A,
        "curve_b": B,
        "curve_order_checked_unreduced": curve_ok,
        "curve_p": P,
        "curve_r": R,
        "curve_r_bits": R.bit_length(),
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "ok": (
            violations == 0
            and runs_succeeded == trials
            and total_oracle_queries == trials * ELL
            and total_valid_sigs == trials * (ELL + 1)
        ),
        "oracle_queries_per_run": ELL,
        "oracle_queries_total": total_oracle_queries,
        "ros_runs_succeeded": runs_succeeded,
        "ros_runs_total": trials,
        "runtime_ms_bucket": "<1000ms" if elapsed < 1.0 else "<30000ms",
        "runtime_under_1s": (elapsed < 1.0),
        "runtime_under_30s": (elapsed < 30.0),
        "task": "T-8065",
        "valid_distinct_sigs_per_run": ELL + 1,
        "valid_distinct_sigs_total": total_valid_sigs,
        "violations": violations,
    }
    print(f"Elapsed (diagnostic): {elapsed:.3f}s")
    print(
        f"T-8065 BLLOR ROS Attack (ell={ELL}): runs={runs_succeeded}/{trials}, "
        f"oracle_queries={ELL}/run ({total_oracle_queries} total), "
        f"valid_distinct_sigs={ELL + 1}/run ({total_valid_sigs} total), "
        f"elapsed={elapsed:.3f}s, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
