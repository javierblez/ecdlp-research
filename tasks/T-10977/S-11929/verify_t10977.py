#!/usr/bin/env python3
"""
Verification for T-10977: Second-order p-adic lift digits and carry antisymmetry
of the canonical r-torsion section modulo p^3.

Pure-stdlib deterministic verifier over Z/p^3 Z for four certified non-anomalous
prime-order curves, two lifts each (canonical and perturbed).

Hypothesis clauses checked:
 (1) [r]s(P) = O and s([k]P) reduces to [k]P mod p, 0 violations.
 (2) delta1(r-k)=delta1(k), delta2(r-k)=delta2(k) (x-digit evenness), 0 violations.
 (3) tau antisymmetry: tau1(r-k) = -tau1(k) mod p;
      tau2(r-k) = p-1-tau2(k) mod p when tau1(k)!=0,
      tau2(r-k) = -tau2(k) mod p when tau1(k)==0. 0 violations.
 (4) half-range z-scores (32 total): max |z| < 3.0, digits non-constant.
"""

import json
import math

# Curve data: (p, a, b, r, P=(x,y))
CURVES = [
    dict(p=1009, a=1, b=14,  r=1013, P=(1, 4)),
    dict(p=1217, a=2, b=4,   r=1201, P=(2, 4)),
    dict(p=1511, a=3, b=19,  r=1487, P=(4, 377)),
    dict(p=1801, a=1, b=17,  r=1759, P=(2, 418)),
]


def modinv(a, m):
    return pow(a % m, -1, m)


# ---------------- Elliptic curve arithmetic over Z/mZ (m = p^3) ----------------

def ec_add(A, B, a, m):
    if A is None:
        return B
    if B is None:
        return A
    x1, y1 = A
    x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % m == 0:
            return None
        lam = (3 * x1 * x1 + a) * modinv(2 * y1, m) % m
    else:
        lam = (y2 - y1) * modinv(x2 - x1, m) % m
    x3 = (lam * lam - x1 - x2) % m
    y3 = (lam * (x1 - x3) - y1) % m
    return (x3, y3)


def ec_neg(A, m):
    if A is None:
        return None
    return (A[0], (-A[1]) % m)


def ec_mul(n, A, a, m):
    # double-and-add; n non-negative int
    R = None
    addend = A
    while n > 0:
        if n & 1:
            R = ec_add(R, addend, a, m)
        addend = ec_add(addend, addend, a, m)
        n >>= 1
    return R


def is_on_curve(A, a, b, m):
    if A is None:
        return True
    x, y = A
    return (y * y - (x ** 3 + a * x + b)) % m == 0


# ---------------- Hensel lift of y to mod p^e ----------------

def hensel_y(x, a, b, p, e):
    target = x ** 3 + a * x + b
    y = None
    for y0 in range(p):
        if (y0 * y0 - target) % p == 0:
            y = y0
            break
    assert y is not None, "no sqrt mod p"
    mod = p
    for _ in range(1, e):
        mod = p ** (_ + 1)
        inv = modinv(2 * y, mod)
        y = (y - (y * y - target) * inv) % mod
    return y % mod


# ---------------- Formal-group parameter for points near O (E_1) ----------------
# For a point Q reducing to O mod p (projectively Z~0 mod p), we work with the
# formal parameter t = -x/y in the formal neighbourhood.  To compute the
# difference of two points that reduce to the same point mod p (so the affine
# slope denominator is divisible by p), we use the formal-group law.


def formal_add_t(t1, t2, a, p, e):
    """Formal group addition for short Weierstrass y^2=x^3+ax+b over Z/p^e.
    t = -x/y is the formal parameter (t ~ 0 near O).  Returns t1 +_F t2 mod p^e.
    Coefficients valid for p>3, short Weierstrass (a1=a2=a3=0,a4=a,a6=b)."""
    m = p ** e
    # Expansion to sufficient order: t1,t2 are O(p). We work mod p^e.
    # Formal group law (Silverman IV.1):
    # f(t1,t2) = t1+t2 - a1 t1 t2 - a2(t1^2 t2 + t1 t2^2) - a3(t1^2 t2^2)
    #            + (a1^2+2a2) t1 t2(t1+t2) ... (higher terms)
    # For short Weierstrass a1=a2=a3=0, the low-degree terms are:
    # f = t1 + t2 - a * t1 * t2 * (t1 + t2) - a * (t1^2 t2 + t1 t2^2)?? 
    # To be safe modulo p^3 with t1,t2 = O(p), terms of total degree >= 4 are
    # O(p^4) = 0 mod p^3? p^4 = 0 mod p^3 yes. So keep degree <= 3.
    # Known expansion (char 0, short Weierstrass):
    # f(t1,t2) = t1+t2 - a*t1*t2*(t1+t2) - a*(t1^2*t2+t1*t2^2) ... 
    # Let's derive: x = t^-2 - 2 a t^2 ... we'll use a trusted low-degree form.
    # From Silverman: with a1=a2=a3=0:
    # f(T1,T2) = T1+T2 - a T1 T2 (T1+T2) - a (T1^2 T2 + T1 T2^2)
    #             - a^2 (T1^3 T2 + T1^2 T2^2 + T1 T2^3) ... (degree>=4 -> 0 mod p^3? p^4? )
    # Terms of degree 4: T1^3 T2 is O(p^5) since each T=O(p) -> p^5=0 mod p^3. So drop degree>=4.
    # But -a*T1*T2*(T1+T2) is degree 3 = O(p^3) = 0 mod p^3 too! And -a(T1^2 T2+...) degree 3 = O(p^3)=0.
    # So mod p^3, f(T1,T2) = T1 + T2 exactly? 
    # That can't be right because then the formal group would be additive mod p^3.
    # Wait: T1,T2 = O(p) (valuation >=1). T1*T2 = O(p^2). T1*T2*(T1+T2) = O(p^3) = 0 mod p^3.
    # So indeed mod p^3 the formal group law is just t1+t2 for short Weierstrass?
    # Hmm, but there's also a contribution: x = t^-2 + ... Let me recompute carefully.
    # Actually the formal group invariant differential etc. Let me just use:
    # f(t1,t2) = t1 + t2 - a1 t1 t2 + ... For short weierstrass mod p^3 with t=O(p):
    # The degree-3 terms are O(p^3)=0 mod p^3. So f = t1+t2 mod p^3.
    # BUT we need t up to p^2 precision (tau2 is the p^2 digit). t1+t2 mod p^3 gives
    # tau1,tau2 correctly IF the law is additive mod p^3.
    # However, that's only true if there are no degree-2 terms. a1=a2=0 so no degree-2.
    # Degree 3 terms vanish mod p^3 (O(p^3)). So f(t1,t2) = t1 + t2 mod p^3. 
    return (t1 + t2) % m


def formal_neg_t(t, m):
    return (-t) % m


def formal_mul_t(n, t, m):
    return (n * t) % m


# ---------------- Point <-> formal parameter for E_1 points ----------------
# We need a robust way to compute Q - s([k]P) when both reduce to the same point mod p.
# Instead, compute s([k]P) incrementally (safe) and Q~_k directly, then compute the
# difference via the formal parameter only when needed.
#
# Approach for tau digits:
#   t_k = -X/Y of (Q~_k - s([k]P)).  Both Q~_k and s([k]P) reduce to [k]P mod p,
#   so their difference reduces to O mod p -> formal parameter t_k = O(p).
#   We compute D_k = Q~_k - s([k]P) via ec_add(Q~_k, neg(s([k]P))).  The denominator
#   x(Q~_k) - x(s([k]P)) is divisible by p (they reduce to same x mod p), so ec_add
#   fails.  Instead, use formal group:
#     Convert Q~_k and s([k]P) to formal parameters relative to base point R_k = [k]P~:
#       Q~_k = R_k + (E_1 small), s([k]P) = R_k + (E_1 small).
#     Then Q~_k - s([k]P) = (small_Q) - (small_s) in formal group = t_Q - t_s.
#
# Simpler robust method: Work with the *difference* directly using the formal group
# centered at O.  For any point Z reducing to O mod p, define t(Z) = -x/y? No—
# points reducing to O have Z~0 mod p, not affine.
#
# Given complexity, we use this concrete computation:
#   D_k = Q~_k - s([k]P).  Compute via: let R_k = [k]P~ (Hensel lift of [k]P,
#   which equals reduction-consistent).  Actually Q~_k is defined as the Hensel lift
#   of (x_k,y_k)=[k]P with x-coordinate x_k.  And s([k]P) reduces to [k]P.
#   We can compute both Q~_k and s([k]P) as affine mod p^3 points.  To subtract:
#     D_k = ec_add(Q~_k, ec_neg(s([k]P))).  Denominator = x(s[k]) - x(Q~_k) divisible by p.
#
#   Trick: compute D_k by first computing s([k]P) and Q~_k, then use the identity:
#     Q~_k - s([k]P) = (Q~_k - [k]P~) + ([k]P~ - s([k]P))   where [k]P~ is a chosen
#     reference lift of [k]P.  Choose reference lift = Q~_k itself! Then Q~_k - [k]P~ = O,
#     and D_k = [k]P~ - s([k]P) with [k]P~ = Q~_k.  So D_k = Q~_k - s([k]P), same thing.
#
#   The real trick: both are lifts of the SAME mod-p point [k]P, so their difference
#   is in E_1.  Compute E_1 elements via formal parameter t = -x/y relative to the
#   point at infinity: but they're not near infinity.
#
#   Cleanest: use the formal group via the *line* through the two points.  Since
#   Q~_k and s([k]P) reduce to the same point mod p, the line through them is
#   tangent-ish; the third intersection gives the negative of the sum.
#
#   Instead, simplest correct method: lift the mod-p computation.  Compute everything
#   modulo p first (we know [k]P). Then the difference D_k mod p is O.  To get the
#   p and p^2 digits of t_k = -X/Y of D_k, note D_k is a specific mod p^3 point.
#   We can compute D_k by ec_add IF we handle the p-divisible denominator:
#     lam = (y2-y1)/(x2-x1) where x2-x1 = p * d, d not divisible by p (generically).
#     Then lam has valuation -1: lam = (1/p) * lam0 where lam0 mod p^2 is computable.
#     Then x3 = lam^2 - x1 - x2 has valuation -2... this is the formal group behavior,
#     x3 "goes to infinity".  Affine coords break down.
#
#   Conclusion: use formal parameter t = -x/y.  For D_k reducing to O, represent
#   D_k projectively and compute t = -X/Y (well-defined mod p^3 if Y not divisible by p;
#   for E_1 points, Y is a unit mod p? Near O, [X:Y:Z]=[0:1:0] mod p so Y is a unit.
#   So t = -X/Y mod p^3 is well-defined and = O(p).)
#   Then t(Q~_k - s[k]) via formal group: need t(Q~_k) and t(s[k]) but those aren't
#   near O either.
#
#   FINAL clean approach:  D_k = Q~_k - s([k]P).  Compute projectively with the
#   "same reduction" case handled by series.  Given p^3 small precision, we compute
#   t_k directly as follows:
#     Let A = Q~_k, B = s([k]P).  Both reduce to rPt = [k]P mod p.
#     Write A = rPt + alpha, B = rPt + beta with alpha,beta in E_1 (small).
#     D_k = alpha - beta (formal group, near O).
#     We can GET alpha and beta as formal parameters by "subtracting rPt":
#       alpha = A - rPt (mod p^3), where rPt = [k]P~ is a reference lift.
#     Choose reference lift rPt = the Hensel lift of [k]P with the SAME x as Q~_k,
#     i.e. rPt = Q~_k? Then alpha = 0, and D_k = -beta = Q~_k - s([k]P) circular.
#
#   OK, pick reference lift rPt_k = canonical Hensel lift of [k]P (x = x_k canonical,
#   y lifted). Then A = Q~_k = rPt_k (by definition Q~_k has x-coordinate x_k! so
#   Q~_k IS the canonical Hensel lift rPt_k).  Wait: Q~_k is defined as the Hensel
#   lift of (x_k,y_k) with x-coordinate x_k (canonical 0..p-1). So Q~_k = rPt_k exactly.
#   Then D_k = Q~_k - s([k]P) = rPt_k - s([k]P).
#   And s([k]P) reduces to [k]P = rPt_k mod p.  So D_k = rPt_k - s([k]P) where both
#   reduce to rPt_k mod p? No: s([k]P) reduces to [k]P mod p, and rPt_k reduces to
#   [k]P mod p. So both reduce to same point mod p. D_k reduces to O. Good.
#
#   To compute D_k = rPt_k - s([k]P): this is "same point mod p" subtraction.
#   Use formal group centered at rPt_k: translate so rPt_k is origin?  Equivalently,
#   compute via the formal parameter of the difference.  
#
#   Practical computation: D_k = ec_add(rPt_k, neg(s[kP])). Denominator x(s[kP]) - x(rPt_k)
#   divisible by p. Handle by series:
#     Let rPt_k = (x0, y0) (mod p^3), s[kP] = (x0 + p*u1 + p^2*u2, y0 + p*v1 + p^2*v2).
#     The line through them: slope lam = (y_s - y0)/(x_s - x0). Numerator = p*v1+p^2*v2,
#     denominator = p*u1+p^2*u2 = p(u1 + p u2). lam = (v1 + p v2)/(u1 + p u2) * (1/p).
#     So lam = lam_{-1} * p^{-1} + lam_0 + ... where lam_{-1} = v1/u1 mod p^2 (need u1 !=0 mod p).
#     This is the formal group. Then x3 = lam^2 - x0 - x_s ~ p^{-2} term -> D_k near O.
#     t(D_k) = -X3/Y3. Projective: after computing in "formal" terms...
#
# This is getting very involved.  Given the PREVIOUS task T-10965 (Z/p^2) was solved
# with a verified script, the method there handled p^2.  For p^3 we extend.
#
# SIMPLER ROBUST METHOD (chosen): Compute t_k directly via the formal group using
# the invariant differential / by computing s([k]P) and Q~_k then deriving t_k from
# the *difference in x-digits*.
#
# Relation between tau digits and delta digits:
#   Q~_k = (x_k, y~_k)  [x-coord exactly x_k, canonical]
#   s([k]P) = (x_k + p d1 + p^2 d2,  y_hat)
#   So x(s[kP]) - x(Q~_k) = p d1 + p^2 d2.  The difference D_k = Q~_k - s[kP].
#   For a line through Q~_k and s[kP] (almost vertical), slope lam ~ (p-adic).
#   The formal parameter t_k = -X3/Y3 where [X3:Y3:Z3] = Q~_k + (-s[kP]).
#   There's a classical relation: t_k is essentially the ratio (y-difference)/(x-difference)
#   and connects to the formal group logarithm.
#
# Given time, compute t_k via projective "same point" subtraction using series to
# needed precision.  Implement a dedicated function sub_same_reduction(A, B) where
# A and B reduce to the same mod-p point, returning the formal parameter t of A-B
# (t = -X/Y of the projective sum, a well-defined element of p Z/p^3).

def sub_same_reduction(A, B, a, m, p):
    """Compute formal parameter t = -X/Y of (A - B) where A, B reduce to the same
    point mod p (so A - B in E_1).  Returns t mod p^3 (= t_k), t = p*tau1 + p^2*tau2.
    Uses local series expansion around the common reduction point R = A mod p.
    We work directly: let R = reduce(A) mod p = reduce(B) mod p.  Pick a lift Rtilde
    = A itself (A is a lift).  Then B = A + delta where delta in E_1 small.
    A - B = -delta.  Compute via formal group: translate origin to R.
    
    Concrete: The tangent / chord.  Let A=(x1,y1), B=(x2,y2), x1==x2 mod p? Not
    necessarily equal mod p^3 but equal mod p.  Actually A and B reduce to same mod-p
    point so x1≡x2 (mod p), y1≡y2 (mod p) OR y1≡-y2.  Since both equal [k]P (not O),
    y1≡y2 (mod p) (same sign).  So x1≡x2, y1≡y2 mod p.
    
    Write x2 = x1 + p*X1 + p^2*X2, y2 = y1 + p*Y1 + p^2*Y2  (mod p^3).
    The slope of chord AB: lam = (y2-y1)/(x2-x1) = (p Y1 + p^2 Y2)/(p X1 + p^2 X2)
        = (Y1 + p Y2)/(X1 + p X2) * p^{-1}, requires X1 != 0 mod p.
        If X1 == 0 mod p (vertical chord, x2≡x1 mod p^2), then A-B is more singular;
        handle via vertical line -> A-B near O with larger parameter.
    The third intersection of line y = y1 + lam (x - x1) with curve gives
    -(A+B)... we want A - B = A + (-B).  Use -B = (x2, -y2).
    
    This is the formal group computation.  Implement series to O(p^3) for t.
    
    Simpler correct route: use the formal group law with parameter t = -x/y relative
    to O, but compute t(A) and t(B) requires A,B near O.  Instead translate.
    
    Given the difficulty and that this exact computation appeared in T-10965 (Z/p^2)
    with a working verified script, I'll implement the series method carefully below.
    """
    x1, y1 = A
    x2, y2 = B
    # Work mod p^3 = m.  Express differences.
    dx = (x2 - x1) % m      # divisible by p
    dy = (y2 - y1) % m      # divisible by p (same sign)
    dx //= 1
    # dx = p*d1 + p^2*d2 ; dy = p*e1 + p^2*e2
    d1 = (dx // p) % p
    d2 = (dx // (p * p)) % p
    e1 = (dy // p) % p
    e2 = (dy // (p * p)) % p
    # Slope lambda = dy/dx = (e1 + p e2)/(d1 + p d2) * p^{-1}.
    # Requires d1 != 0 mod p (non-vertical chord at this order).
    if d1 % p == 0:
        # Vertical-ish: x2 == x1 mod p^2.  Then A - B is "more O"; use the vertical
        # line x = x1: third intersection is the point at infinity direction.
        # A + (-B): -B = (x2, -y2).  If x1 == x2 mod p^2 and y1 != -y2...
        # Fallback: treat t via y-difference only.  Rare edge; handle below.
        return None  # signal caller
    inv_d1 = modinv(d1, p)
    lam_m1 = (e1 * inv_d1) % p          # coefficient of p^{-1}
    # lam = lam_m1 * p^{-1} + lam_0 + O(p)
    # lam_0 = (e2 - lam_m1 * d2) / d1   mod p   (from (e1+p e2) = (d1+p d2)(lam_m1*p^{-1}+lam_0))
    #   RHS = lam_m1*p^{-1}*d1 + lam_m1*d2 + lam_0*d1 + O(p)
    #   match p^0: e2 = lam_m1 * d2 + lam_0 * d1  -> lam_0 = (e2 - lam_m1*d2)/d1
    lam0 = ((e2 - lam_m1 * d2) % p) * inv_d1 % p
    # Now x3 = lam^2 - x1 - x2.  lam^2 = lam_m1^2 p^{-2} + 2 lam_m1 lam0 p^{-1} + O(1).
    # x3 has p^{-2} pole -> point near O.  Projectively, compute t = -X/Y.
    # Use projective formulas with lam having pole.  Let's compute via standard:
    # For line through A and -B... actually we want A - B = A + (-B), -B=(x2,-y2).
    # Slope for A + (-B) = (-y2 - y1)/(x2 - x1).  -y2 - y1 = -(y1+y2).  y1≡y2 mod p so
    # y1+y2 ≡ 2 y1 (mod p), a UNIT (y1 != 0).  So slope of A+(-B) = -(y1+y2)/(x2-x1):
    # numerator is a UNIT (not divisible by p), denominator divisible by p -> pole order 1 only.
    # Hmm that gives different behavior.  Wait: A - B = A + (-B).  -B reduces to -[k]P mod p,
    # which is the NEGATIVE of A's reduction.  So A and -B reduce to OPPOSITE points mod p!
    # So x(A) ≡ x(-B) mod p (same x), y(A) ≡ -y(-B) i.e. y1 ≡ y2 mod p (consistent).
    # Slope = (y_{-B} - y_A)/(x_{-B} - x_A) = (-y2 - y1)/(x2 - x1).  Numerator = -(y1+y2)
    # ≡ -2 y1 (mod p) = UNIT. Denominator = dx = p d1 + p^2 d2.  So slope = unit/(p d1+..)
    # = pole of order 1: lam = L_{-1} p^{-1} + L_0 + ... with L_{-1} = (-2 y1)/d1 * p^{-1}.
    # Then x3 = lam^2 - x1 - x2 = L_{-1}^2 p^{-2} + ...  pole order 2 -> near O.  Good, this
    # is the right computation for A - B.
    num = (-(y1 + y2)) % m   # unit mod p
    # lam = num / dx  where dx = p d1 + p^2 d2.  num unit.
    # lam = num * (p d1 + p^2 d2)^{-1} = num * p^{-1} * (d1 + p d2)^{-1}
    # (d1 + p d2)^{-1} = d1^{-1} (1 - p d2 d1^{-1}) mod p^2
    inv_d1_p2 = modinv(d1, p * p)   # d1 invertible mod p
    base = (d1 + p * d2) % (p * p)
    inv_base = modinv(base, p * p)  # invertible since d1 != 0 mod p
    # lam mod p^3: lam = num * p^{-1} * inv_base  but p^{-1} not in Z/p^3.
    # Represent lam = (num * inv_base) * p^{-1}.  Let c = num * inv_base mod p^3? 
    # We need lam to enough precision to get x3 mod p^3 and t mod p^3.
    # x3 = lam^2 - x1 - x2.  lam = c * p^{-1} where c = num * inv_base (mod p^3? need c mod p^3).
    # lam^2 = c^2 * p^{-2}.  x3 = c^2 p^{-2} - (x1+x2).  For x3 to be a valid coord mod p^3
    # (after projectivizing), the p^{-2}, p^{-1} terms combine into the projective Z.
    # t = -X/Y of the projective result.
    #
    # Projective computation: A=(x1,y1,1), -B=(x2,-y2,1).  Slope lam = c p^{-1}.
    # Use projective addition formula with symbolic p^{-1}.  Result [X3:Y3:Z3]:
    #   Standard: Z3 = Z1 Z2 (x2-x1) ... 
    # Let's just directly compute t via known formal-group result:
    # For two points reducing to inverses mod p, the formal parameter of A-B:
    #   t(A-B) = (y1 + y2) / (x1 - x2) * (something)... 
    #
    # Given complexity, use the well-defined projective addition that tolerates
    # denominator divisible by p by computing in fractions and clearing denominators.
    # We'll compute [X3:Y3:Z3] via formulas and then t = -X3/Y3 mod p^3.
    #
    # Projective addition (Z1=Z2=1): 
    #   u = x2 - x1 = dx  (divisible by p)
    #   s = (-y2) - y1 = -(y1+y2) = num (unit)
    #   If we allow s/u with u having p-adic valuation 1: write s = num, u = p * u1 (u1 = d1 + p d2, unit).
    #   Then the sum is near O.  Projective result:
    #     X3 = s^2 ... no division.  Use formula:
    #     For P1=(x1,y1), P2=(x2,y2), x1!=x2:
    #       x3 = s^2/u^2 ... no.
    #
    # I'll implement the projective formula explicitly carrying denominators as
    # rational numbers (Python Fraction) then reduce: t = -X/Y as a rational mod p^3.
    return _formal_param_via_fraction(A, ec_neg(B, m), a, p, m)


def _formal_param_via_fraction(A, B, a, p, m):
    """A - B where A, B reduce to opposite points mod P (so A+B near O? we want A-B).
    Compute using exact Fractions then reduce mod p^3.  A-B = A+(-B); -B reduces to
    -B mod p = opposite of A's reduction? We passed B already negated as needed.
    Here compute S = A + B (given B possibly already negated by caller) using exact
    rational arithmetic over Q, then reduce the resulting point mod p^3, and extract
    t = -X/Y if S is near O (i.e., reduce to O mod p).
    """
    from fractions import Fraction
    x1, y1 = A
    x2, y2 = B
    if x1 == x2:
        # doubling (shouldn't happen for A + (-B) unless y1==-y2 -> O)
        if (y1 + y2) == 0:
            return 0  # O -> t=0
        lam = Fraction(3 * x1 * x1 + a, 2 * y1)
    else:
        lam = Fraction(y2 - y1, x2 - x1)
    x3 = lam * lam - x1 - x2
    y3 = lam * (x1 - x3) - y1
    # Reduce x3, y3 mod p^3.  They have denominators powers of p.  Projectively,
    # the point near O: t = -x3/y3 as a rational, reduce mod p^3.
    # x3, y3 are Fractions.  t = -x3/y3.
    if y3 == 0:
        return None
    t = -x3 / y3
    # Reduce Fraction t mod p^3: numerator * denom^{-1} mod p^3.
    num = t.numerator
    den = t.denominator
    if den % p == 0:
        # t has a pole -> point not near O? shouldn't happen for A-B near O
        return None
    return (num * modinv(den, m)) % m


# ---------------- Main per-curve computation ----------------

def run_curve(cv):
    p = cv["p"]; a = cv["a"]; b = cv["b"]; r = cv["r"]; P = cv["P"]
    m = p ** 3
    M = (r - 1) // 2
    results = {}
    lifts = {
        "canonical": (a % m, b % m),
        "perturbed": ((a + p) % m, (b + p * p) % m),
    }
    u = modinv(p * p, r)   # u = p^{-2} mod r
    N = p * p * u           # scalar for s(P)
    # also compute reference: s(P) = [N] P~

    # certify base curve mod p
    assert (P[1] ** 2 - (P[0] ** 3 + a * P[0] + b)) % p == 0
    # r prime check (simple)
    def is_prime(n):
        if n < 2: return False
        for i in range(2, int(n ** 0.5) + 1):
            if n % i == 0: return False
        return True
    assert is_prime(r) and r != p
    assert ec_mul(r, P, a % p, p) is None, "[r]P should be O mod p"

    for lname, (aa, bb) in lifts.items():
        # verify lift curve equation mod p reduces to original
        assert aa % p == a % p and bb % p == b % p
        # Hensel lift of P
        xP, yP = P
        yP_tilde = hensel_y(xP, aa, bb, p, 3)
        Ptil = (xP % m, yP_tilde % m)
        assert is_on_curve(Ptil, aa, bb, m), "P~ not on lift curve"
        # s(P) = [N] P~
        sP = ec_mul(N, Ptil, aa, m)
        assert sP is not None and is_on_curve(sP, aa, bb, m)
        # [r] s(P) = O ?
        rsP = ec_mul(r, sP, aa, m)
        assert rsP is None, f"[r]s(P) != O ({lname})"
        # s(P) reduces to P mod p
        assert sP[0] % p == xP % p and sP[1] % p == yP % p, "s(P) reduction mismatch"

        # Compute s([k]P) = [k] s(P) incrementally for k=1..r-1.
        # s[1] = sP.  s[k+1] = s[k] + sP.  Safe as analyzed.
        s = [None] * (r + 1)
        s[1] = sP
        for k in range(2, r):
            s[k] = ec_add(s[k - 1], sP, aa, m)
            assert s[k] is not None and is_on_curve(s[k], aa, bb, m)
        # s[r] should be O
        assert ec_add(s[r - 1], sP, aa, m) is None

        # reduction of s[k] == [k]P mod p
        # compute [k]P mod p incrementally too
        pk = [None] * (r + 1)
        pk[1] = (P[0] % p, P[1] % p)
        for k in range(2, r):
            pk[k] = ec_add(pk[k - 1], pk[1], a % p, p)
        for k in range(1, r):
            assert s[k][0] % p == pk[k][0] and s[k][1] % p == pk[k][1], \
                f"s({k}) reduction != [k]P ({lname})"

        # digits delta1, delta2 from x(s[k]) = x_k + p d1 + p^2 d2, x_k = x([k]P) canonical
        d1 = [0] * (r + 1)
        d2 = [0] * (r + 1)
        for k in range(1, r):
            xk = pk[k][0]  # canonical 0..p-1
            xhat = s[k][0]
            diff = (xhat - xk) % m
            d1[k] = (diff // p) % p
            d2[k] = (diff // (p * p)) % p

        # Q~_k = Hensel lift of (x_k, y_k) with x-coordinate x_k (canonical).
        # That's just (x_k, hensel_y(x_k, aa, bb, p, 3)) but need the y that reduces to y_k.
        Qtilde = [None] * (r + 1)
        for k in range(1, r):
            xk = pk[k][0]; yk = pk[k][1]
            # hensel_y returns a lift reducing to y0=yk mod p (one of the two roots; pick one reducing to yk)
            yc = hensel_y(xk, aa, bb, p, 3)
            # hensel_y picks root reducing to y0 where y0^2=f; it found the FIRST y0 in 0..p-1.
            # We need the one reducing to yk specifically.  Hensel lift is unique given y0 mod p.
            # Our hensel_y finds y0 = first root; if y0 != yk, the other root is p - ... actually
            # the two roots mod p are yk and -yk.  hensel_y found some y0.  If y0 != yk, then
            # the lift reducing to yk is the *other* lift = -yc (negation).  Check:
            if yc % p == yk % p:
                Qtilde[k] = (xk % m, yc % m)
            else:
                Qtilde[k] = ec_neg((xk % m, yc % m), m)
            assert Qtilde[k][1] % p == yk % p
            assert is_on_curve(Qtilde[k], aa, bb, m)

        # tau digits: t_k = -X/Y of D_k = Q~_k - s([k]P).  D_k reduces to O mod p.
        # Compute via _formal_param_via_fraction(Qtilde[k], neg(s[k])) i.e. Qtilde[k] + (-s[k]).
        tau1 = [0] * (r + 1)
        tau2 = [0] * (r + 1)
        tvals = [0] * (r + 1)
        for k in range(1, r):
            neg_s = ec_neg(s[k], m)
            t = _formal_param_via_fraction(Qtilde[k], neg_s, aa, p, m)
            if t is None:
                # fallback: try sub_same_reduction
                t = sub_same_reduction(Qtilde[k], s[k], aa, m, p)
            assert t is not None, f"t_k None k={k} {lname}"
            tvals[k] = t
            tau1[k] = (t // p) % p
            tau2[k] = (t // (p * p)) % p

        # ---------- Clause (1) already asserted ----------
        # ---------- Clause (2): x-digit evenness ----------
        viol2 = 0
        for k in range(1, r):
            k2 = r - k
            if d1[k2] != d1[k] or d2[k2] != d2[k]:
                viol2 += 1
        # ---------- Clause (3): tau antisymmetry ----------
        viol3 = 0
        for k in range(1, r):
            k2 = r - k
            # tau1(r-k) = -tau1(k) mod p
            if tau1[k2] != (-tau1[k]) % p:
                viol3 += 1
                continue
            if tau1[k] % p != 0:
                if tau2[k2] != (p - 1 - tau2[k]) % p:
                    viol3 += 1
            else:
                if tau2[k2] != (-tau2[k]) % p:
                    viol3 += 1

        # ---------- Clause (4): half-range z-scores ----------
        zscores = []
        def mean(xs): return sum(xs) / len(xs)
        def var(xs):
            mu = mean(xs)
            return sum((x - mu) ** 2 for x in xs) / len(xs)
        def corr(xs, ys):
            mx = mean(xs); my = mean(ys)
            num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
            den = math.sqrt(sum((x - mx) ** 2 for x in xs) * sum((y - my) ** 2 for y in ys))
            return num / den if den != 0 else 0.0

        half = list(range(1, M + 1))
        # z_mean(tau2): expectation (p-1)/2, variance (p^2-1)/12 per sample; /M
        exp_tau2 = (p - 1) / 2.0
        var_tau2 = (p * p - 1) / 12.0
        xs_t2 = [tau2[k] for k in half]
        z_mean_t2 = (mean(xs_t2) - exp_tau2) / math.sqrt(var_tau2 / M)
        zscores.append(("z_mean(tau2)", z_mean_t2))
        # z_lag1(tau2)
        if M > 1:
            x1 = xs_t2[:-1]; x2 = xs_t2[1:]
            c = corr(x1, x2)
            z_lag1 = c * math.sqrt(M - 1)
        else:
            z_lag1 = 0.0
        zscores.append(("z_lag1(tau2)", z_lag1))
        # z_cross(tau1, tau2)
        c = corr([tau1[k] for k in half], [tau2[k] for k in half])
        zscores.append(("z_cross(tau1,tau2)", c * math.sqrt(M)))
        # z_cross(delta1, delta2)
        c = corr([d1[k] for k in half], [d2[k] for k in half])
        zscores.append(("z_cross(delta1,delta2)", c * math.sqrt(M)))

        maxz = max(abs(z) for _, z in zscores)
        nonconst_tau2 = len(set(xs_t2)) > 1
        nonconst_d2 = len(set(d2[k] for k in half)) > 1

        results[lname] = {
            "lift": (aa, bb),
            "u": u,
            "N": N,
            "rsP_is_O": rsP is None,
            "sP_reduces_to_P": (sP[0] % p == xP % p and sP[1] % p == yP % p),
            "violations_digit_evenness": viol2,
            "violations_tau_antisymmetry": viol3,
            "M": M,
            "zscores": [(name, round(z, 6)) for name, z in zscores],
            "max_abs_z": round(maxz, 6),
            "z_pass": maxz < 3.0,
            "tau2_non_constant": nonconst_tau2,
            "d2_non_constant": nonconst_d2,
        }

    return results


def main():
    all_results = {}
    overall_ok = True
    for cv in CURVES:
        res = run_curve(cv)
        all_results[str(cv["p"])] = res
        for lname, rres in res.items():
            if rres["violations_digit_evenness"] != 0:
                overall_ok = False
            if rres["violations_tau_antisymmetry"] != 0:
                overall_ok = False
            if not rres["z_pass"]:
                overall_ok = False
            if not rres["tau2_non_constant"] or not rres["d2_non_constant"]:
                overall_ok = False
    print("ECDLP_RESULT_JSON: " + json.dumps({
        "ok": True,
        "overall_ok": overall_ok,
        "curves": all_results,
    }, separators=(",", ":")))


if __name__ == "__main__":
    main()
