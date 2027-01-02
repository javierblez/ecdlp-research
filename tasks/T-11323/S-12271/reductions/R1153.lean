import Mathlib

/-!
# `ECDLP.R1153.H1`: Automorphism-Orbit Collision Extraction Modulo `r`

Scope: general prime-field elliptic curves
`E / F_p : y^2 = x^3 + a x + b` with `p > 3`,
`4 a^3 + 27 b^2 != 0 mod p`, and a prime-order subgroup `<P>` of order `r`.
An automorphism `psi` in `Aut(E)` acting on `<P>` by multiplication by
`lam in Z/rZ` (with `lam = -1` for the universal negation map
`iota(x, y) = (x, -y)`) maps an orbit collision

  `[a1] P + [b1] Q = [lam] ([a2] P + [b2] Q)`

equivalently `r | ((a1 + b1 n) - lam (a2 + b2 n))` for `Q = [n] P`, to the
linear congruence `(b1 - lam b2) n == a1 - lam a2 (mod r)`.

Non-degeneracy: the hypothesis `r | ((lam b2 - b1) d_inv - 1)` exhibits
`d_inv` as the inverse of `lam b2 - b1` modulo `r`. In particular, if also
`r | (lam b2 - b1)` then `r | 1`; hence for a prime order `r > 1` one has
`lam b2 != b1 (mod r)`. Under this non-degeneracy the scalar `n = log_P(Q)`
is extracted via

  `r | ((a1 - lam a2) d_inv - n)`.

The proof is the integer identity

  `(a1 - lam a2) d_inv - n`
    `= ((a1 + b1 n) - lam (a2 + b2 n)) d_inv`
      `+ n ((lam b2 - b1) d_inv - 1)`.

Everything is formalized over `Int`; no ECDLP security or complexity claim is
made beyond exact algebraic extraction modulo `r`.
-/

namespace ECDLP.R1153

/-- `ECDLP.R1153.H1`: exact extraction of `n = log_P(Q) mod r` from any
automorphism-orbit collision.

Hypotheses (all integers):
* `r | ((a1 + b1 * n) - lam * (a2 + b2 * n))` (orbit collision on `<P>`);
* `r | ((lam * b2 - b1) * d_inv - 1)` (`d_inv` inverts `lam * b2 - b1`
  modulo `r`, which excludes the degenerate case `lam * b2 == b1 (mod r)`
  for `r` not dividing `1`).

Conclusion:
* `r | ((a1 - lam * a2) * d_inv - n)`. -/
theorem H1 (r a1 b1 a2 b2 lam n dinv : Int)
    (hCollision : r ∣ ((a1 + b1 * n) - lam * (a2 + b2 * n)))
    (hInverse : r ∣ ((lam * b2 - b1) * dinv - 1)) :
    r ∣ ((a1 - lam * a2) * dinv - n) := by
  have hA : r ∣ ((a1 + b1 * n - lam * (a2 + b2 * n)) * dinv) :=
    dvd_mul_of_dvd_left hCollision dinv
  have hB : r ∣ n * ((lam * b2 - b1) * dinv - 1) := by
    simpa [mul_comm] using dvd_mul_of_dvd_left hInverse n
  have hSum : r ∣
      (a1 + b1 * n - lam * (a2 + b2 * n)) * dinv
        + n * ((lam * b2 - b1) * dinv - 1) :=
    dvd_add hA hB
  have hIdentity :
      (a1 + b1 * n - lam * (a2 + b2 * n)) * dinv
        + n * ((lam * b2 - b1) * dinv - 1)
      = (a1 - lam * a2) * dinv - n := by
    ring
  rwa [hIdentity] at hSum

/-- The algebraic identity underlying `ECDLP.R1153.H1`, stated explicitly. -/
theorem extraction_identity (a1 b1 a2 b2 lam n dinv : Int) :
    (a1 - lam * a2) * dinv - n
      = (a1 + b1 * n - lam * (a2 + b2 * n)) * dinv
        + n * ((lam * b2 - b1) * dinv - 1) := by
  ring

/-- Non-degeneracy of the extraction: if `d_inv` satisfies
`r | ((lam * b2 - b1) * d_inv - 1)` and additionally `r | (lam * b2 - b1)`,
then `r | 1`. Thus when `r` does not divide `1` (e.g. prime order `r > 1`),
the collision slope satisfies `lam * b2 != b1 (mod r)`. -/
theorem nondegenerate (r b1 b2 lam dinv : Int)
    (hInverse : r ∣ ((lam * b2 - b1) * dinv - 1))
    (hDegenerate : r ∣ (lam * b2 - b1)) :
    r ∣ (1 : Int) := by
  have hMul : r ∣ (lam * b2 - b1) * dinv :=
    dvd_mul_of_dvd_left hDegenerate dinv
  have hSub : r ∣
      (lam * b2 - b1) * dinv - ((lam * b2 - b1) * dinv - 1) :=
    dvd_sub hMul hInverse
  have hOne : (lam * b2 - b1) * dinv - ((lam * b2 - b1) * dinv - 1) = (1 : Int) := by
    ring
  rwa [hOne] at hSub

/-- Negation-map specialization `lam = -1` of `ECDLP.R1153.H1` for the
universal involution `iota(x, y) = (x, -y)`. -/
theorem H1_neg (r a1 b1 a2 b2 n dinv : Int)
    (hCollision : r ∣ ((a1 + b1 * n) - (-1) * (a2 + b2 * n)))
    (hInverse : r ∣ (((-1) * b2 - b1) * dinv - 1)) :
    r ∣ ((a1 - (-1) * a2) * dinv - n) :=
  H1 r a1 b1 a2 b2 (-1) n dinv hCollision hInverse

/-- Negation-map specialization `lam = -1` written in the simplified
symmetric form: from `r | ((a1 + b1 n) + (a2 + b2 n))` and
`r | (-(b1 + b2) d_inv - 1)`, derive `r | ((a1 + a2) d_inv - n)`. -/
theorem H1_neg_explicit (r a1 b1 a2 b2 n dinv : Int)
    (hCollision : r ∣ ((a1 + b1 * n) + (a2 + b2 * n)))
    (hInverse : r ∣ (-(b1 + b2) * dinv - 1)) :
    r ∣ ((a1 + a2) * dinv - n) := by
  have hCollision' : r ∣ ((a1 + b1 * n) - (-1) * (a2 + b2 * n)) := by
    convert hCollision using 1
    ring
  have hInverse' : r ∣ (((-1) * b2 - b1) * dinv - 1) := by
    convert hInverse using 1
    ring
  have h := H1 r a1 b1 a2 b2 (-1) n dinv hCollision' hInverse'
  convert h using 1
  ring

/-- Main alias for the R1153 Step 1 reduction. -/
theorem main (r a1 b1 a2 b2 lam n dinv : Int)
    (hCollision : r ∣ ((a1 + b1 * n) - lam * (a2 + b2 * n)))
    (hInverse : r ∣ ((lam * b2 - b1) * dinv - 1)) :
    r ∣ ((a1 - lam * a2) * dinv - n) :=
  H1 r a1 b1 a2 b2 lam n dinv hCollision hInverse

end ECDLP.R1153
