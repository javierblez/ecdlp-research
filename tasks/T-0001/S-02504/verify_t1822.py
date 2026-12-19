#!/usr/bin/env python3
"""T-1822 stdlib verifier: certifies the 8 curves, verifies all 200 planted
targets, checks a deterministic sample of recovered scalars by [k]P == Q,
re-runs the aggregation, prints one JSON line. ~5 s."""
import json, sys, math, random, gzip, base64, os

_MR = (2,3,5,7,11,13,17,19,23,29,31,37)
def is_prime(n):
    if n < 2: return False
    for q in _MR:
        if n % q == 0: return n == q
    d = n-1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in _MR:
        x = pow(a, d, n)
        if x == 1 or x == n-1: continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else:
            return False
    return True

def ec_add(P, Q, p, b):
    if P is None: return Q
    if Q is None: return P
    x1,y1 = P; x2,y2 = Q
    if x1 == x2:
        if (y1+y2) % p == 0: return None
        lam = (3*x1*x1) * pow(2*y1, -1, p) % p
    else:
        lam = (y2-y1) * pow(x2-x1, -1, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1-x3) - y1) % p)

def ec_mul(k, P, p, b):
    R = None; A = P
    while k:
        if k & 1: R = ec_add(R, A, p, b)
        A = ec_add(A, A, p, b); k >>= 1
    return R

def main():
    inst = json.load(open("inst48_t1822.json"))["instances"]
    curves = {}
    checks = {"curves_ok": 0, "curves_bad": 0, "targets_ok": 0, "targets_bad": 0,
              "k_sample_ok": 0, "k_sample_bad": 0}
    for d in inst:
        ci = d["curve"]
        p, b, r = d["p"], d["b"], d["r"]
        P = (d["Px"], d["Py"]); Q = (d["Qx"], d["Qy"])
        if ci in curves:
            continue
        okc = (is_prime(p) and is_prime(r) and p % 3 == 1
               and (d["Py"]*d["Py"] - d["Px"]**3 - b) % p == 0
               and (27*b*b) % p != 0
               and r > 4*math.isqrt(p)
               and pow(d["beta"], 3, p) == 1 and d["beta"] != 1)
        if okc:
            # lambda^2+lambda+1 == 0 mod r and [lam]P = phi(P) = (beta*Px, Py)
            L = d["lam"]
            lam_ok = ((L*L + L + 1) % r == 0
                      and ec_mul(L, P, p, b) == (d["beta"]*d["Px"] % p, d["Py"]))
            okc = lam_ok and ec_mul(r, P, p, b) is None
        curves[ci] = okc
        if okc: checks["curves_ok"] += 1
        else: checks["curves_bad"] += 1
    for d in inst:
        if not curves[d["curve"]]:
            checks["targets_bad"] += 1; continue
        p, b = d["p"], d["b"]
        P = (d["Px"], d["Py"]); Q = (d["Qx"], d["Qy"])
        if ec_mul(d["n"], P, p, b) == Q: checks["targets_ok"] += 1
        else: checks["targets_bad"] += 1

    if not os.path.exists("runs_t1822.tsv"):
        with open("runs_t1822.tsv.gz.b64") as f:
            data = gzip.decompress(base64.b64decode(f.read()))
        open("runs_t1822.tsv", "wb").write(data)
    rows = []
    seen = set()
    for l in open("runs_t1822.tsv"):
        f = l.split()
        if len(f) != 51 or f[0] != "t1822": continue
        key = (int(f[1]), int(f[2]), int(f[3]), int(f[4]))
        if key in seen: continue
        seen.add(key)
        rows.append(dict(pol=int(f[1]), J=int(f[2]), DB=int(f[3]), inst=int(f[4]),
                         ok=int(f[6]), k=int(f[10])))
    solved_rows = [r for r in rows if r["ok"] == 1 and r["k"] > 0]
    rng = random.Random(0x1822)
    sample = sorted(rng.sample(range(len(solved_rows)), min(60, len(solved_rows))))
    for idx in sample:
        r0 = solved_rows[idx]
        d = inst[r0["inst"]]
        p, b = d["p"], d["b"]
        P = (d["Px"], d["Py"]); Q = (d["Qx"], d["Qy"])
        if ec_mul(r0["k"], P, p, b) == Q: checks["k_sample_ok"] += 1
        else: checks["k_sample_bad"] += 1

    import subprocess
    r = subprocess.run([sys.executable, "-I", "analyze_t1822.py"], capture_output=True, text=True)
    agg = json.loads(r.stdout.strip().splitlines()[-1])
    ok = (checks["curves_bad"] == 0 and checks["targets_bad"] == 0
          and checks["k_sample_bad"] == 0 and agg["ok"])
    print(json.dumps({"ok": ok, "checks": checks, "rows": agg["rows"], "ok_rows": agg["ok_rows"]}))

if __name__ == "__main__":
    main()
