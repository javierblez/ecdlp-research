import Mathlib.Tactic

namespace ECDLP.R356

/--
Atkin conjugate-eigenvalue trace identities over an arbitrary commutative ring.

Let `lam1`, `lam2` be the two Frobenius eigenvalues with Vieta data
`lam1 + lam2 = t` and `lam1 * lam2 = p` (for an elliptic curve over `F_p`,
`t` is the trace of Frobenius and `p` is the field characteristic).
Then:
1. `lam1^2 + lam2^2 = t^2 - 2*p`,
2. `(lam1 - lam2)^2 = t^2 - 4*p`,
3. `t^2 = (lam1^2 + lam2^2) + 2*p`.
-/
theorem H3 {R : Type*} [CommRing R]
    (lam1 lam2 t p : R)
    (hsum : lam1 + lam2 = t)
    (hprod : lam1 * lam2 = p) :
    lam1 ^ 2 + lam2 ^ 2 = t ^ 2 - 2 * p ∧
    (lam1 - lam2) ^ 2 = t ^ 2 - 4 * p ∧
    t ^ 2 = (lam1 ^ 2 + lam2 ^ 2) + 2 * p := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsum, ← hprod]
    ring
  · rw [← hsum, ← hprod]
    ring
  · rw [← hsum, ← hprod]
    ring

/-- First trace identity isolated as a named lemma. -/
theorem trace_sq_sum {R : Type*} [CommRing R]
    (lam1 lam2 t p : R)
    (hsum : lam1 + lam2 = t)
    (hprod : lam1 * lam2 = p) :
    lam1 ^ 2 + lam2 ^ 2 = t ^ 2 - 2 * p :=
  (H3 lam1 lam2 t p hsum hprod).1

/-- Discriminant identity isolated as a named lemma. -/
theorem discriminant_sq {R : Type*} [CommRing R]
    (lam1 lam2 t p : R)
    (hsum : lam1 + lam2 = t)
    (hprod : lam1 * lam2 = p) :
    (lam1 - lam2) ^ 2 = t ^ 2 - 4 * p :=
  (H3 lam1 lam2 t p hsum hprod).2.1

/-- Third trace identity isolated as a named lemma. -/
theorem trace_sq_decomp {R : Type*} [CommRing R]
    (lam1 lam2 t p : R)
    (hsum : lam1 + lam2 = t)
    (hprod : lam1 * lam2 = p) :
    t ^ 2 = (lam1 ^ 2 + lam2 ^ 2) + 2 * p :=
  (H3 lam1 lam2 t p hsum hprod).2.2

/--
Atkin ratio form over a field: when `lam1 * lam2 = p != 0` and
`zeta = lam1 / lam2`, we have `t^2 = p * (zeta + zeta^{-1} + 2)`.
This is the algebraic identity verified numerically over `F_{ell^2}`
for Atkin primes `ell` in `verify_t8179.py`.
-/
theorem H3_zeta {K : Type*} [Field K]
    (lam1 lam2 t p : K)
    (hsum : lam1 + lam2 = t)
    (hprod : lam1 * lam2 = p)
    (hp : p ≠ 0) :
    t ^ 2 = p * (lam1 / lam2 + (lam1 / lam2)⁻¹ + 2) := by
  have hlam1 : lam1 ≠ 0 := by
    intro h
    apply hp
    rw [← hprod, h, zero_mul]
  have hlam2 : lam2 ≠ 0 := by
    intro h
    apply hp
    rw [← hprod, h, mul_zero]
  have h3 := (H3 lam1 lam2 t p hsum hprod).2.2
  have hterm1 : p * (lam1 / lam2) = lam1 ^ 2 := by
    rw [← hprod]
    field_simp [hlam2]
  have hterm2 : p * ((lam1 / lam2)⁻¹) = lam2 ^ 2 := by
    rw [← hprod]
    field_simp [hlam1]
  rw [h3]
  rw [← hterm1, ← hterm2]
  ring

/--
For an Atkin prime, the Frobenius eigenvalues are conjugate under the
quadratic-extension involution, so the ratio `zeta = lam1 / lam2` has norm
one: `zeta * (conjugate zeta) = 1`. In the ratio form this is equivalent to
`p * (zeta + zeta^{-1} + 2) = t^2`, recorded here as the symmetric version.
-/
theorem H3_zeta_symm {K : Type*} [Field K]
    (lam1 lam2 t p : K)
    (hsum : lam1 + lam2 = t)
    (hprod : lam1 * lam2 = p)
    (hp : p ≠ 0) :
    (lam1 ^ 2 + lam2 ^ 2) + 2 * p = p * (lam1 / lam2 + (lam1 / lam2)⁻¹ + 2) := by
  rw [← H3_zeta lam1 lam2 t p hsum hprod hp]
  exact (H3 lam1 lam2 t p hsum hprod).2.2.symm

end ECDLP.R356
