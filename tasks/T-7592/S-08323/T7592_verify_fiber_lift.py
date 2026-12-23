#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7592 fiber-lift bijectivity and anomalous mod-p invariance."""
import json


def k_of(r, m, k_component):
    """In G = K x Z/rZ with pi(k,h)=h, kOf((k,h)) is r*k mod m."""
    return (r * k_component) % m


def main():
    violations = 0
    coprime_fiber_checks = 0
    coprime_fiber_cases = 0
    ratio_cases = 0
    anomalous_cases = 0

    # Coprime r, m: check every fiber and every residue has exactly one preimage.
    for r, m in [(2, 3), (3, 5), (4, 9), (5, 7), (7, 8), (9, 10)]:
        assert __import__("math").gcd(r, m) == 1
        coprime_fiber_cases += 1
        # H = Z/rZ has r*H = 0. G = Z/mZ x Z/rZ, i(k)=(k,0), pi(k,h)=h.
        for q in range(r):
            images = {}
            fiber = [(k, q) for k in range(m)]
            for k, h in fiber:
                val = k_of(r, m, k)
                images.setdefault(val, []).append((k, h))
                coprime_fiber_checks += 1
            if set(images) != set(range(m)):
                violations += 1
            if any(len(v) != 1 for v in images.values()):
                violations += 1

        # Ratio map: choose a fixed lift P_tilde with unit u = psi(kOf P).
        rinv = pow(r, -1, m)
        u = (r * rinv) % m  # = 1, a unit
        uinv = pow(u, -1, m)
        for q in range(r):
            ratio_images = set()
            for k in range(m):
                ratio_images.add((k_of(r, m, k) * uinv) % m)
            ratio_cases += 1
            if ratio_images != set(range(m)):
                violations += 1

    # Anomalous contrast: r = p, m = p^(e-1), e >= 2.
    for p, e in [(3, 2), (3, 3), (5, 2), (5, 3), (7, 2)]:
        m = p ** (e - 1)
        anomalous_cases += 1
        for q in range(p):
            residues = []
            for k in range(m):
                # psi(p * x) = k_of(p, m, k), reduced modulo p.
                residues.append(k_of(p, m, k) % p)
                # also check all pairs via the set of residues
            if len(set(residues)) != 1:
                violations += 1
            # Explicit pairwise check on a deterministic subset.
            for k1 in range(0, m, max(1, m // 7)):
                for k2 in range(0, m, max(1, m // 5)):
                    if (k_of(p, m, k1) % p) != (k_of(p, m, k2) % p):
                        violations += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "coprime_fiber_cases": coprime_fiber_cases,
        "coprime_fiber_preimage_checks": coprime_fiber_checks,
        "ratio_map_cases": ratio_cases,
        "anomalous_cases": anomalous_cases,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
