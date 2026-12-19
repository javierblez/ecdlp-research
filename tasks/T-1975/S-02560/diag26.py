import engine_grid42 as e
import math, time, json, sys
from multiprocessing import Pool

BITS = 26
NC = 20
NT = 5
# cells: (J, DB, escape, w)
CELLS = []
for w in (16, 96):
    for J, DB in ((16, 7), (32, 7), (64, 7)):
        for esc in ("det", "rand"):
            CELLS.append((J, DB, esc, w))

_G = {}

def _init(curves, cells):
    _G["curves"] = curves
    _G["cells"] = cells

def _job(t):
    ci, vi, ti = t
    J, DB, esc, w = _G["cells"][vi]
    r = e.solve_instance(_G["curves"][ci], ti, J, DB, esc, w=w)
    r.update({"cell": vi, "curve": ci, "target": ti})
    return r

def F_int(theta):
    if theta <= 1e-12:
        return 1.0
    k = math.pi / 2.0
    th = theta; th2 = th * th
    def f(u):
        br = 0.5*u*u - th*u - th2*math.expm1(-u/th)
        if br < 0: br = 0.0
        x = -k*br
        return 0.0 if x < -745 else math.exp(x)
    U = th + 16.0
    n = int((U) / 0.02) + 1
    h = U / n
    s = 0.0
    for i in range(n + 1):
        u = i * h
        wgt = 1 if i == 0 or i == n else (4 if i % 2 == 1 else 2)
        s += wgt * f(u)
    return s * h / 3.0

if __name__ == "__main__":
    curves = e.find_curves(bits=BITS, ncurves=NC)
    rs = [c["r"] for c in curves]
    sb = sum(math.sqrt(r) for r in rs) / NC
    print("curves", len(curves), "bits", BITS, "sqrt(r) mean %.1f" % sb, flush=True)
    tasks = [(ci, vi, ti) for vi in range(len(CELLS)) for ci in range(NC) for ti in range(NT)]
    t0 = time.time()
    res = []
    with Pool(10, initializer=_init, initargs=(curves, CELLS)) as pool:
        for r in pool.imap_unordered(_job, tasks, chunksize=2):
            res.append(r)
    print("elapsed %.1fs" % (time.time() - t0), "n", len(res), "bad", sum(1 for r in res if not (r["solved"] and r["ok"])))
    c = math.sqrt(math.pi / 4.0)
    by = {}
    for r in res:
        by.setdefault(r["cell"], []).append(r)
    print("%-4s %-3s %-4s %-4s %-5s %-6s %8s %8s %8s %8s %8s %7s %7s" % ("w", "J", "DB", "esc", "x", "theta", "predV1", "measured", "rel%", "esc/dp", "det_pred", "rand/det", "sqrt"))
    means = {}
    for vi, (J, DB, esc, w) in enumerate(CELLS):
        rows = by[vi]
        adds = [r["adds"] for r in rows]
        meas = sum(adds) / len(adds)
        means[(w, J, DB, esc)] = meas
        x = (1 << DB) / (2.0 * J)
        g = 1.0 if esc == "det" else math.sqrt(1.0 + x)
        preds = []
        for cv in curves:
            th = w * (1 << DB) / (c * math.sqrt(cv["r"]))
            preds.append(c * math.sqrt(cv["r"]) * F_int(th) * g)
        pred = sum(preds) / len(preds)
        thm = w * (1 << DB) / (c * sb)
        esc_dp = sum(r["escapes"] for r in rows) / max(1, sum(r["dps"] for r in rows))
        ratio = ""
        if esc == "rand":
            ratio = "%.3f" % (meas / means[(w, J, DB, "det")])
        print("%-4d %-3d %-4d %-4s %-5.2f %-6.2f %8.0f %8.0f %+8.1f %8.3f %8s %7s %7.3f" % (
            w, J, DB, esc, x, thm, pred, meas, 100 * (meas - pred) / pred, esc_dp,
            "", ratio, math.sqrt(1 + x) if esc == "rand" else 1.0), flush=True)
