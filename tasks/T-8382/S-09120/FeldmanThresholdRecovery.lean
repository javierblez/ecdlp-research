import Mathlib.Tactic

/-!
# T-8382 companion: Feldman VSS 3-of-n modular secret recovery

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R370`
proving `ECDLP.R370.H2`: whenever three shares satisfy
`r | (s_i - (a0 + a1*x_i + a2*x_i^2))` and `r | (D*inv - 1)`, then
`r | ((L1*s1 + L2*s2 + L3*s3)*inv - a0)`.
-/

namespace ECDLP.R370

/-- Cleared-denominator common denominator `D` for 3-point Lagrange
interpolation. -/
def lagD {R : Type*} [CommRing R] (x1 x2 x3 : R) : R :=
  (x2 - x1) * (x3 - x1) * (x3 - x2)

/-- Cleared-denominator Lagrange weight `L1`. -/
def lagL1 {R : Type*} [CommRing R] (_x1 x2 x3 : R) : R :=
  x2 * x3 * (x3 - x2)

/-- Cleared-denominator Lagrange weight `L2`. -/
def lagL2 {R : Type*} [CommRing R] (x1 _x2 x3 : R) : R :=
  x3 * x1 * (x1 - x3)

/-- Cleared-denominator Lagrange weight `L3`. -/
def lagL3 {R : Type*} [CommRing R] (x1 x2 _x3 : R) : R :=
  x1 * x2 * (x2 - x1)

/-- Weighted Lagrange identity used by `H2`. -/
theorem H1_lagrange_weighted {R : Type*} [CommRing R]
    (x1 x2 x3 a0 a1 a2 : R) :
    lagL1 x1 x2 x3 * (a0 + a1 * x1 + a2 * x1 ^ 2) +
      lagL2 x1 x2 x3 * (a0 + a1 * x2 + a2 * x2 ^ 2) +
      lagL3 x1 x2 x3 * (a0 + a1 * x3 + a2 * x3 ^ 2) =
    lagD x1 x2 x3 * a0 := by
  dsimp only [lagL1, lagL2, lagL3, lagD]
  ring

/-- **T-8382 target theorem `ECDLP.R370.H2`**: modular 3-of-n Feldman secret
reconstruction from three share-consistency congruences and `D * inv = 1`. -/
theorem H2 {R : Type*} [CommRing R]
    (r a0 a1 a2 x1 x2 x3 s1 s2 s3 inv : R)
    (h1 : r ∣ (s1 - (a0 + a1 * x1 + a2 * x1 ^ 2)))
    (h2 : r ∣ (s2 - (a0 + a1 * x2 + a2 * x2 ^ 2)))
    (h3 : r ∣ (s3 - (a0 + a1 * x3 + a2 * x3 ^ 2)))
    (hinv : r ∣ (lagD x1 x2 x3 * inv - 1)) :
    r ∣ ((lagL1 x1 x2 x3 * s1 + lagL2 x1 x2 x3 * s2 +
        lagL3 x1 x2 x3 * s3) * inv - a0) := by
  have hS : r ∣ (lagL1 x1 x2 x3 * s1 + lagL2 x1 x2 x3 * s2 +
      lagL3 x1 x2 x3 * s3 - lagD x1 x2 x3 * a0) := by
    have hcomb : r ∣
        lagL1 x1 x2 x3 * (s1 - (a0 + a1 * x1 + a2 * x1 ^ 2)) +
        lagL2 x1 x2 x3 * (s2 - (a0 + a1 * x2 + a2 * x2 ^ 2)) +
        lagL3 x1 x2 x3 * (s3 - (a0 + a1 * x3 + a2 * x3 ^ 2)) := by
      exact dvd_add (dvd_add
        (dvd_mul_of_dvd_right h1 (lagL1 x1 x2 x3))
        (dvd_mul_of_dvd_right h2 (lagL2 x1 x2 x3)))
        (dvd_mul_of_dvd_right h3 (lagL3 x1 x2 x3))
    have hH := (H1_lagrange_weighted x1 x2 x3 a0 a1 a2)
    have heq :
        lagL1 x1 x2 x3 * (s1 - (a0 + a1 * x1 + a2 * x1 ^ 2)) +
        lagL2 x1 x2 x3 * (s2 - (a0 + a1 * x2 + a2 * x2 ^ 2)) +
        lagL3 x1 x2 x3 * (s3 - (a0 + a1 * x3 + a2 * x3 ^ 2)) =
        lagL1 x1 x2 x3 * s1 + lagL2 x1 x2 x3 * s2 +
        lagL3 x1 x2 x3 * s3 - lagD x1 x2 x3 * a0 := by
      linear_combination -hH
    rwa [heq] at hcomb
  have hcomb2 : r ∣ (lagL1 x1 x2 x3 * s1 + lagL2 x1 x2 x3 * s2 +
        lagL3 x1 x2 x3 * s3 - lagD x1 x2 x3 * a0) * inv +
      (lagD x1 x2 x3 * inv - 1) * a0 :=
    dvd_add (dvd_mul_of_dvd_left hS inv) (dvd_mul_of_dvd_left hinv a0)
  have heq2 :
      (lagL1 x1 x2 x3 * s1 + lagL2 x1 x2 x3 * s2 +
        lagL3 x1 x2 x3 * s3 - lagD x1 x2 x3 * a0) * inv +
      (lagD x1 x2 x3 * inv - 1) * a0 =
      (lagL1 x1 x2 x3 * s1 + lagL2 x1 x2 x3 * s2 +
        lagL3 x1 x2 x3 * s3) * inv - a0 := by
    ring
  rwa [heq2] at hcomb2

end ECDLP.R370
