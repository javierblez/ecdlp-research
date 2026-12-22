#!/usr/bin/env python3
"""Pure-stdlib verifier for the Checklist-4 aggregate report card.

Builds synthetic ECDLP report-card records for small prime-field curves and
checks every field: context/curve nonsingularity, unique ZMod-r discrete log,
group-order prime factorization and cofactor arithmetic, optional exact
embedding-degree certificate, and every typed structural finding (including an
anomalous card with optional embedding absent and a trace-zero card).
"""

from __future__ import annotations

import json
import time

PRIMES = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def factor_primes(n: int) -> list[int]:
    out = []
    d = 2
    m = n
    while d * d <= m:
        while m % d == 0:
            out.append(d)
            m //= d
        d += 1
    if m > 1:
        out.append(m)
    assert all(is_prime(q) for q in out)
    prod = 1
    for q in out:
        prod *= q
    assert prod == n
    return out


def inv(x: int, p: int) -> int:
    return pow(x % p, p - 2, p)


def point_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def scalar_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k:
        if k & 1:
            R = point_add(R, Q, a, p)
        Q = point_add(Q, Q, a, p)
        k >>= 1
    return R


def curve_points(a: int, b: int, p: int):
    pts = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if y * y % p == rhs:
                pts.append((x, y))
    return pts


def find_curves(count: int = 8):
    out = []
    for p in PRIMES:
        for a in range(1, p):
            for b in range(1, p):
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue
                pts = curve_points(a, b, p)
                N = 1 + len(pts)
                factors = factor_primes(N)
                r = factors[-1]
                if not is_prime(r) or r < 5 or r == p:
                    continue
                out.append({"p": p, "a": a, "b": b, "pts": pts,
                            "N": N, "factors": factors, "r": r})
                break
            else:
                continue
            break
        if len(out) == count:
            break
    assert len(out) == count
    return out


def embedding_degree(p: int, r: int) -> int:
    assert r != p and p % r != 0
    cur = p % r
    k = 1
    while cur != 1:
        cur = cur * p % r
        k += 1
    return k


def make_finding(kind: str, **kw) -> dict:
    return {"type": kind, **kw}


def find_frobenius_finding(p: int, trace: int) -> dict:
    for ell in [3, 5, 2, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]:
        if not is_prime(ell):
            continue
        for root in range(ell):
            if (root * root - trace * root + p) % ell == 0:
                return make_finding("frobeniusRoot", p=p, trace=trace,
                                    ell=ell, root=root)
    raise AssertionError("no Frobenius root found")


def make_card(p: int, a: int, b: int, forced_r: int | None = None,
              include_embedding: bool | None = None) -> tuple[dict, dict]:
    pts = curve_points(a, b, p)
    N = 1 + len(pts)
    factors = factor_primes(N)
    r = forced_r if forced_r is not None else factors[-1]
    assert is_prime(r) and N % r == 0
    c = N // r
    assert c > 0 and N == r * c

    # Base point of exact order r and target.
    P = None
    for cand in pts:
        if scalar_mul(c, cand, a, p) is not None:
            P = scalar_mul(c, cand, a, p)
            break
    if P is None:
        for cand in pts:
            if cand is not None and scalar_mul(r, cand, a, p) is None:
                P = cand
                break
    assert P is not None and scalar_mul(r, P, a, p) is None
    n0 = r // 2 if r >= 3 else 1
    Q = scalar_mul(n0, P, a, p)
    assert Q is not None
    sols = [n for n in range(r) if scalar_mul(n, P, a, p) == Q]
    assert sols == [n0]

    embedding = None
    if include_embedding is None:
        include_embedding = (r != p)
    k = None
    if include_embedding:
        k = embedding_degree(p, r)
        assert pow(p, k, r) == 1
        assert all(pow(p, d, r) != 1 for d in range(1, k))
        assert (pow(p, k) - 1) % r == 0
        assert all(pow(p, k // q, r) != 1 for q in set(factor_primes(k)))
        embedding = {"degree": k, "r_prime": True}

    trace = p + 1 - N
    findings = []
    if N == p:
        findings.append(make_finding("anomalousOrder", p=p, order=N))
    if N == p + 1:
        findings.append(make_finding("traceZeroOrder", p=p, order=N))
    if embedding is not None:
        findings.append(make_finding("smallEmbedding", p=p, r=r,
                                     K=k, exponent=k))
    B = max(factors)
    findings.append(make_finding("smoothOrder", N=N, B=B, factors=factors))
    findings.append(make_finding("torusDivisor", p=p, d=2, factors=[2]))
    Kneg = max(0, k - 1) if k is not None else 1
    findings.append(make_finding("excluded", statement="smallEmbedding",
                                 p=p, r=r, K=Kneg))
    findings.append(make_finding("scalarAutomorphism", r=r, degree=2,
                                 zeta=(-1) % r))
    # Rational torsion finding: choose a prime factor m of N and a point of order m.
    m_tors = next(q for q in factors if q > 1)
    Pt = None
    for cand in pts:
        if cand is not None and scalar_mul(m_tors, cand, a, p) is None:
            # Ensure not lower order for prime m_tors.
            if all(scalar_mul(e, cand, a, p) is not None
                   for e in range(1, m_tors) if m_tors % e == 0):
                Pt = cand
                break
    assert Pt is not None
    findings.append(make_finding("rationalTorsion", m=m_tors, point=Pt))
    # Twist order finding and actual twist count check.
    Ntw = p + 1 + trace
    ns = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)
    tw_pts = curve_points(a * ns * ns % p, b * ns * ns * ns % p, p)
    assert 1 + len(tw_pts) == Ntw
    assert trace * trace <= 4 * p
    findings.append(make_finding("twistOrder", p=p, trace=trace,
                                 twistOrder=Ntw))
    findings.append(find_frobenius_finding(p, trace))

    card = {
        "curve": {"p": p, "a": a, "b": b},
        "context": {"r": r, "base": P, "target": Q, "dlog": n0},
        "order": {"N": N, "factors": factors, "r": r, "c": c},
        "embedding": embedding,
        "findings": findings,
    }
    check_card(card)
    return card, {"p": p, "a": a, "b": b, "pts": pts,
                  "N": N, "factors": factors, "r": r}


def check_card(card: dict) -> int:
    p, a, b = card["curve"]["p"], card["curve"]["a"], card["curve"]["b"]
    assert is_prime(p) and (4 * a * a * a + 27 * b * b) % p != 0
    pts = curve_points(a, b, p)
    N = 1 + len(pts)
    order = card["order"]
    r, c, factors = order["r"], order["c"], order["factors"]
    assert order["N"] == N and N == r * c and r > 0 and c > 0
    assert is_prime(r) and all(is_prime(q) for q in factors)
    prod = 1
    for q in factors:
        prod *= q
    assert prod == N
    # Context: base order r and unique discrete log.
    base = tuple(card["context"]["base"]) if card["context"]["base"] is not None else None
    target = tuple(card["context"]["target"]) if card["context"]["target"] is not None else None
    assert base in pts and (target is None or target in pts)
    assert scalar_mul(r, base, a, p) is None
    assert all(scalar_mul(d, base, a, p) is not None for d in range(1, r))
    n0 = card["context"]["dlog"]
    sols = [n for n in range(r) if scalar_mul(n, base, a, p) == target]
    assert sols == [n0]
    # Embedding optional certificate.
    emb = card["embedding"]
    if emb is not None:
        k = emb["degree"]
        assert r != p and k > 0 and pow(p, k, r) == 1
        assert all(pow(p, d, r) != 1 for d in range(1, k))
        assert all(pow(p, k // q, r) != 1 for q in set(factor_primes(k)))
    else:
        assert r == p
    trace = p + 1 - N
    findings = card["findings"]
    assert len(findings) > 0
    for f in findings:
        t = f["type"]
        if t == "anomalousOrder":
            assert is_prime(f["p"]) and f["order"] == p and trace == 1
        elif t == "traceZeroOrder":
            assert is_prime(f["p"]) and f["order"] == p + 1 and trace == 0
        elif t == "smallEmbedding":
            assert is_prime(f["r"]) and 0 < f["exponent"] <= f["K"]
            assert pow(f["p"], f["exponent"], f["r"]) == 1
        elif t == "smoothOrder":
            assert all(is_prime(q) and q <= f["B"] for q in f["factors"])
            prod2 = 1
            for q in f["factors"]:
                prod2 *= q
            assert prod2 == f["N"]
            for q in range(2, f["N"] + 1):
                if f["N"] % q == 0 and is_prime(q):
                    assert q <= f["B"]
        elif t == "scalarAutomorphism":
            rr, zeta, deg = f["r"], f["zeta"], f["degree"]
            assert is_prime(rr) and rr % 2 == 1 and deg == 2
            assert pow(zeta, deg, rr) == 1 and zeta % rr != 1
        elif t == "rationalTorsion":
            Pt = tuple(f["point"])
            m = f["m"]
            assert m > 1 and Pt in pts
            assert scalar_mul(m, Pt, a, p) is None
            assert all(scalar_mul(e, Pt, a, p) is not None
                       for e in range(1, m) if m % e == 0)
        elif t == "twistOrder":
            assert f["twistOrder"] == p + 1 + trace
            assert trace * trace <= 4 * p
        elif t == "frobeniusRoot":
            ell, root = f["ell"], f["root"]
            assert is_prime(ell)
            assert (root * root - f["trace"] * root + f["p"]) % ell == 0
        elif t == "torusDivisor":
            pp, dd = f["p"], f["d"]
            assert is_prime(pp) and pp != 2 and dd > 0 and (pp + 1) % dd == 0
            assert all(is_prime(q) for q in f["factors"])
            prod2 = 1
            for q in f["factors"]:
                prod2 *= q
            assert prod2 == dd
        elif t == "excluded":
            assert f["statement"] == "smallEmbedding"
            pp, rr, KK = f["p"], f["r"], f["K"]
            assert is_prime(rr)
            assert not any(pow(pp, d, rr) == 1 for d in range(1, KK + 1))
        else:
            raise AssertionError("unknown finding")
    return len(findings)


def main() -> None:
    t0 = time.time()
    cards = []

    # Eight generic curves with embedding certificates and all common findings.
    for C in find_curves(8):
        card, _ = make_card(C["p"], C["a"], C["b"])
        cards.append(card)

    # Explicitly anomalous card (embedding certificate absent).
    anom, _ = make_card(5, 3, 2, forced_r=5, include_embedding=False)
    assert anom["embedding"] is None
    cards.append(anom)

    # Explicit trace-zero card (embedding certificate present).
    tzero, _ = make_card(5, 0, 1, forced_r=3, include_embedding=True)
    assert tzero["embedding"] is not None
    cards.append(tzero)

    findings_checked = 0
    for card in cards:
        findings_checked += check_card(card)
    assert len(cards) == 10
    assert time.time() - t0 < 10.0
    result = {
        "ok": True,
        "report_cards": len(cards),
        "embedding_present": sum(1 for x in cards if x["embedding"] is not None),
        "embedding_absent": sum(1 for x in cards if x["embedding"] is None),
        "findings_checked": findings_checked,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
