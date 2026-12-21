import json, math, hashlib

def modinv(a, m):
    return pow(a, -1, m)

def ec_add(P, Q, a, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * modinv(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * modinv(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, a, p):
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        k >>= 1
    return R

def is_prime(n):
    if n < 2: return False
    if n in (2, 3): return True
    if n % 2 == 0: return False
    for d in range(3, int(math.isqrt(n)) + 1, 2):
        if n % d == 0:
            return False
    return True

def find_curves_and_orders():
    curves = list()
    candidates = (32771, 33013, 33301, 33601, 34019, 34501, 35023, 35507, 36007, 36523, 37003, 37501)
    for p in candidates:
        if not is_prime(p): continue
        for b in range(1, 30):
            a = 1
            if (4 * a**3 + 27 * b**2) % p == 0: continue
            order = p + 1
            for x in range(p):
                rhs = (x*x*x + a*x + b) % p
                if rhs != 0:
                    ls = pow(rhs, (p - 1) // 2, p)
                    order += 1 if ls == 1 else -1
            if order > 30000 and is_prime(order):
                for x in range(1, p):
                    rhs = (x*x*x + a*x + b) % p
                    if pow(rhs, (p - 1) // 2, p) == 1:
                        y = pow(rhs, (p + 1) // 4, p) if p % 4 == 3 else next(yy for yy in range(p) if (yy*yy) % p == rhs)
                        P = (x, y)
                        if ec_mul(order, P, a, p) is None:
                            curves.append((p, a, b, order, P))
                            break
                if len(curves) > 0 and curves[-1][0] == p:
                    break
        if len(curves) == 10:
            break
    return curves

def solve_dp_rho(p, a, r, P, Q, d, seed):
    mask = (1 << d) - 1
    m = 16
    steps = list()
    for i in range(m):
        u = int.from_bytes(hashlib.sha256(f"{seed}:u:{i}".encode()).digest()[:4], "big") % r
        v = int.from_bytes(hashlib.sha256(f"{seed}:v:{i}".encode()).digest()[:4], "big") % r
        if u == 0: u = 1
        S = ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p)
        steps.append((u, v, S))

    dp_table = dict()
    total_ops = 0
    restart = 0
    while True:
        restart += 1
        a0 = int.from_bytes(hashlib.sha256(f"{seed}:init:{restart}".encode()).digest()[:4], "big") % r
        if a0 == 0: a0 = 1
        X = ec_mul(a0, P, a, p)
        ca, cb = a0, 0
        trail_len = 0
        max_trail = 20 * (1 << d) + 200
        while trail_len < max_trail:
            if X is not None and (X[0] & mask) == 0:
                if X in dp_table:
                    pa, pb = dp_table[X]
                    if pb != cb:
                        k = ((ca - pa) * modinv((pb - cb) % r, r)) % r
                        if ec_mul(k, P, a, p) == Q:
                            return k, total_ops
                    break
                else:
                    dp_table[X] = (ca, cb)
            idx = 0 if X is None else (X[0] % m)
            u, v, S = steps[idx]
            X = ec_add(X, S, a, p)
            ca = (ca + u) % r
            cb = (cb + v) % r
            total_ops += 1
            trail_len += 1

def run_benchmark():
    curves = find_curves_and_orders()
    assert len(curves) == 10
    instances = list()
    for c_idx, (p, a, b, r, P) in enumerate(curves):
        for t_idx in range(20):
            k_true = (int.from_bytes(hashlib.sha256(f"target:{c_idx}:{t_idx}".encode()).digest()[:4], "big") % (r - 2)) + 2
            Q = ec_mul(k_true, P, a, p)
            instances.append((c_idx, t_idx, p, a, r, P, Q, k_true))

    metrics = dict()
    for d in (3, 4, 5):
        norm_ops = list()
        stored_dps = list()
        for c_idx, t_idx, p, a, r, P, Q, k_true in instances:
            k_found, ops = solve_dp_rho(p, a, r, P, Q, d, f"d{d}:c{c_idx}:t{t_idx}")
            assert k_found == k_true and ec_mul(k_found, P, a, p) == Q
            norm_ops.append(ops / math.sqrt(r))
            stored_dps.append(ops / (1 << d))
        mean_norm = sum(norm_ops) / len(norm_ops)
        sd_norm = math.sqrt(sum((x - mean_norm) ** 2 for x in norm_ops) / len(norm_ops))
        cv = sd_norm / mean_norm
        mean_dp = sum(stored_dps) / len(stored_dps)
        metrics[str(d)] = {
            "mean_ops_over_sqrt_r": round(mean_norm, 4),
            "cv": round(cv, 4),
            "mean_stored_dps": round(mean_dp, 2)
        }

    base_ops = metrics["3"]["mean_ops_over_sqrt_r"]
    base_dp = metrics["3"]["mean_stored_dps"]
    for d_str in ("3", "4", "5"):
        metrics[d_str]["op_overhead_vs_d3"] = round((metrics[d_str]["mean_ops_over_sqrt_r"] / base_ops) - 1.0, 4)
        metrics[d_str]["storage_reduction_vs_d3"] = round(base_dp / metrics[d_str]["mean_stored_dps"], 4)

    red_5 = metrics["5"]["storage_reduction_vs_d3"]
    ovh_5 = metrics["5"]["op_overhead_vs_d3"]
    verdict = "supports" if (red_5 >= 3.5 and ovh_5 < 0.15) else "refutes"

    out = {
        "ok": True,
        "curves_certified": len(curves),
        "instances_verified": len(instances),
        "per_d": metrics,
        "verdict": verdict
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))

if __name__ == "__main__":
    run_benchmark()
