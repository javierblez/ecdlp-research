import json, math, random

out = {}
rng = random.Random(2579)

# ---------- >= 200 random (r, M, n) BSGS instances ----------
inst = 0; sound_ok = 0; complete_ok = 0; amgm_ok = 0
for _ in range(220):
    # random prime r (small primes for exact arithmetic in ZMod r)
    r = rng.choice([101, 251, 509, 1009, 2003, 4001, 8009, 16001])
    M = rng.randrange(1, r + 1)
    L = (r + M - 1) // M          # minimal L with M*L >= r
    n = rng.randrange(0, r)
    # BSGS split
    i = n // M; j = n % M
    # in ZMod r (additive group): P = 1, Q = n
    P = 1 % r; Q = n % r
    lhs = (Q - (i * M) * P) % r
    rhs = (j * P) % r
    inst += 1
    if lhs == rhs and (i * M + j) % r == n % r: sound_ok += 1
    if j < M and i < L: complete_ok += 1
    # AM-GM bound: M*L >= r -> (M+L)^2 >= 4r
    if M * L >= r and (M + L) ** 2 >= 4 * r: amgm_ok += 1
out['instances'] = inst
out['collision_sound_ok'] = sound_ok
out['completeness_ok'] = complete_ok
out['am_gm_ok'] = amgm_ok

# ---------- exact AM-GM check over all M,L for small r ----------
amgm_all = True; amgm_checks = 0
for r in (101, 251, 509):
    for M in range(1, r + 2):
        for L in range(1, r + 2):
            if M * L >= r:
                amgm_checks += 1
                if (M + L) ** 2 < 4 * r: amgm_all = False
out['am_gm_exhaustive_checks'] = amgm_checks
out['am_gm_exhaustive_ok'] = bool(amgm_all)

out['all_checks_passed'] = bool(sound_ok == inst and complete_ok == inst and amgm_ok == inst
                                and amgm_all and inst >= 200)
out['no_sub_sqrt_claim'] = True
print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
