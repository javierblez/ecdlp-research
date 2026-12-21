#!/usr/bin/env python3
"""Pure-Python stdlib certificate verifier for T-3684 (G2 J=16 cap restarts)."""
import json
import os
import time

HERE = os.path.dirname(os.path.abspath(__file__))
T0 = time.perf_counter()
MASK64 = (1 << 64) - 1

# Published task parameters.
EXPECTED = {
    "A_L1": {
        "p": 17592186043693, "r": 17592182058709, "a": 0, "b": 6,
        "px": 1, "py": 7093479780314, "sec": 5829676688488,
        "jtab": 16, "L": 1,
        "sj": 1802049251077348496, "sw": 9298378798305421108,
        "adds": 11491419, "caps": 2,
    },
    "B_L4": {
        "p": 17592186041863, "r": 17592187710739, "a": 0, "b": 10,
        "px": 2, "py": 8324745800869, "sec": 4495259220779,
        "jtab": 16, "L": 4,
        "sj": 2391276031760234846, "sw": 47583703755502495,
        "adds": 13856977, "caps": 1,
    },
}

def splitmix_next(state):
    state = (state + 0x9e3779b97f4a7c15) & MASK64
    z = state
    z = ((z ^ (z >> 30)) * 0xbf58476d1ce4e5b9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & MASK64
    return (z ^ (z >> 31)) & MASK64, state

def hash_x(z):
    z = ((z ^ (z >> 30)) * 0xbf58476d1ce4e5b9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & MASK64
    return (z ^ (z >> 31)) & MASK64

def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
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

def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 % p) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, p, r=None):
    if r is not None:
        k %= r
    R = None
    A = P
    while k:
        if k & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R

def point_add_mul(a, b, P, Q, p, r):
    return ec_add(ec_mul(a, P, p, r), ec_mul(b, Q, p, r), p)

def canon_point(pt, p):
    x, y = pt
    if y > (p >> 1):
        y = p - y
    return (x, y)

def build_jumps(job, p, r, P, Q):
    J = job["jtab"]
    st = job["sj"]
    out = []
    for _ in range(J):
        da, st = splitmix_next(st)
        db, st = splitmix_next(st)
        da = 1 + da % (r - 1)
        db = 1 + db % (r - 1)
        t = point_add_mul(da, db, P, Q, p, r)
        while t is None:
            da, st = splitmix_next(st)
            da = 1 + da % (r - 1)
            t = point_add_mul(da, db, P, Q, p, r)
        out.append((da, db, t[0], t[1]))
    return out

def initial_walkers(job, p, r, P, Q):
    st = job["sw"]
    out = []
    for _ in range(64):
        a0, st = splitmix_next(st)
        b0, st = splitmix_next(st)
        a0 = 1 + a0 % (r - 1)
        b0 = 1 + b0 % (r - 1)
        t = point_add_mul(a0, b0, P, Q, p, r)
        while t is None:
            a0, st = splitmix_next(st)
            a0 = 1 + a0 % (r - 1)
            t = point_add_mul(a0, b0, P, Q, p, r)
        if t[1] > (p >> 1):
            t = (t[0], p - t[1])
            a0 = (r - a0) % r
            b0 = (r - b0) % r
        out.append((t[0], t[1], a0, b0))
    return out

def state_from_json(s):
    prev = tuple(s["prev"])
    if s["nprev"] != len(prev) or len(prev) > 16:
        raise AssertionError("bad state history length")
    return (s["x"], s["y"], prev)

def step_state(state, p, b, jumps, J, L):
    x, y, prev = state
    nprev = len(prev)
    lag = 0
    for l in range(2, nprev + 1):
        if prev[l - 1] == x:
            lag = l
            break
    jmask = J - 1
    idx = hash_x(x) & jmask
    if lag:
        h0 = idx
        idx = (h0 + 1) & jmask
        for k in range(1, J):
            ci = (h0 + k) & jmask
            jx, jy = jumps[ci][2], jumps[ci][3]
            res = ec_add((x, y), (jx, jy), p)
            if res is None:
                continue
            cx = res[0]
            clash = False
            clim = min(L, nprev)
            for l in range(0, clim + 1):
                hx = x if l == 0 else prev[l - 1]
                if hx == cx:
                    clash = True
                    break
            if (not clash) or k == J - 1:
                idx = ci
                break
    jx, jy = jumps[idx][2], jumps[idx][3]
    res = ec_add((x, y), (jx, jy), p)
    if res is None:
        return None
    nx, ny = res
    if ny > (p >> 1):
        ny = p - ny
    if (ny * ny - (nx * nx % p * nx + b)) % p != 0:
        raise AssertionError("transition left curve")
    return (nx, ny, (x,) + prev[:15])

def verify_cap_event(ev, job, p, r, b, P, Q, jumps, initial):
    assert 0 <= ev["walker"] < 64
    trail_len = ev["trail_length"]
    assert trail_len == 163840, trail_len
    ts = state_from_json(ev["trail_start"])
    x, y, prev = ts
    assert y <= (p >> 1)
    assert (y * y - (x * x % p * x + b)) % p == 0
    # scalar relation for trail start and cap state
    assert point_add_mul(ev["trail_start_a"], ev["trail_start_b"], P, Q, p, r) == (x, y)
    cs = state_from_json(ev["cap_state"])
    assert point_add_mul(ev["cap_a"], ev["cap_b"], P, Q, p, r) == (cs[0], cs[1])
    if ev["trail_start_wsteps"] == 0:
        ix, iy, ia, ib = initial[ev["walker"]]
        assert ts == (ix, iy, ()) and ev["trail_start_a"] == ia and ev["trail_start_b"] == ib
    cur = ts
    seen = {cur: 0}
    states = [cur]
    first = None
    repeat_state = None
    dp_hits = 0
    last_curve_check = 0
    for t in range(1, trail_len + 1):
        cur = step_state(cur, p, b, jumps, job["jtab"], job["L"])
        if cur is None:
            raise AssertionError("cap trail hit infinity")
        if (cur[0] & 4095) == 0:
            dp_hits += 1
        if first is None:
            if cur in seen:
                j = seen[cur]
                first = (j, t - j, t)
                repeat_state = cur
            else:
                seen[cur] = t
                states.append(cur)
    assert cur == cs, "cap state mismatch"
    assert dp_hits == 0 and ev["dp_hits_in_trail"] == 0
    assert first is not None, "no full-state repeat by cap"
    mu, lam, tfirst = first
    assert (mu, lam, tfirst) == (ev["mu"], ev["lambda"], ev["first_repeat"])
    assert tfirst == mu + lam and tfirst < trail_len
    assert repeat_state == state_from_json(ev["repeat_state"])
    assert states[mu] == repeat_state
    cycle = states[mu:tfirst]
    assert len(cycle) == lam
    assert all((s[0] & 4095) != 0 for s in cycle)
    return {
        "job": job["name"], "walker": ev["walker"],
        "trail_start_wsteps": ev["trail_start_wsteps"],
        "trail_length": trail_len, "mu": mu, "lambda": lam,
        "first_repeat": tfirst, "dp_hits": 0, "cycle_dp_free": True,
    }

def main():
    cert = json.load(open(os.path.join(HERE, "certificate.json")))
    jobs = cert["jobs"]
    assert len(jobs) == 2
    events = []
    caps_summary = {}
    total_caps = 0
    for job in jobs:
        name = job["name"]
        assert name in EXPECTED
        E = EXPECTED[name]
        for key, val in E.items():
            if key == "caps":
                continue
            assert job[key] == val, (name, key, job.get(key), val)
        p, r, a, b = job["p"], job["r"], job["a"], job["b"]
        assert p == (1 << 44) - (723 if name == "A_L1" else 2553)
        assert is_prime(p) and is_prime(r)
        P = (job["px"], job["py"])
        Q = (job["qx"], job["qy"])
        assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
        assert ec_mul(r, P, p) is None
        assert ec_mul(job["sec"], P, p, r) == Q
        assert ec_mul(job["rk"], P, p, r) == Q
        assert job["rk"] == job["sec"] and job["solved"] == 1
        jumps = build_jumps(job, p, r, P, Q)
        for i, tup in enumerate(jumps):
            rec = job["jumps"][i]
            assert (rec["da"], rec["db"], rec["x"], rec["y"]) == tup, (name, i)
        initial = initial_walkers(job, p, r, P, Q)
        assert len(job["cap_events"]) == job["caps"] == E["caps"]
        total_caps += job["caps"]
        caps_summary[name] = job["caps"]
        for i, ev in enumerate(job["cap_events"]):
            assert ev["job"] == name and ev["cap_index"] == i
            assert 1 <= ev["cap_global_adds"] <= job["adds"]
            events.append(verify_cap_event(ev, job, p, r, b, P, Q, jumps, initial))
    assert total_caps == 3 and len(events) == 3
    assert caps_summary == {"A_L1": 2, "B_L4": 1}
    verdict = "supports" if all(e["cycle_dp_free"] and e["dp_hits"] == 0 and e["first_repeat"] < e["trail_length"] for e in events) else "inconclusive"
    out = {
        "task": "T-3684", "ok": True, "verdict": verdict,
        "caps": caps_summary, "total_caps": total_caps,
        "trail_cap": 163840,
        "events": events,
        "no_sub_sqrt_claim": True,
        "verify_s": round(time.perf_counter() - T0, 3),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))

if __name__ == "__main__":
    main()
