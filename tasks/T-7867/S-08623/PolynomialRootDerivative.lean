import Mathlib

open Polynomial

namespace PolynomialRootDerivative

/-- A linear factor `X - C a` divides `P` iff `a` is a root of `P`. -/
theorem X_sub_C_dvd_iff_isRoot {F : Type*} [CommRing F] (P : F[X]) (a : F) :
    (X - C a) ∣ P ↔ P.IsRoot a :=
  Polynomial.dvd_iff_isRoot

/-- `(X - C a)^2` divides `P` iff `a` is a root of both `P` and `P'`. -/
theorem sq_dvd_iff_isRoot_derivative {F : Type*} [Field F] (P : F[X]) (a : F) :
    (X - C a) ^ 2 ∣ P ↔ P.IsRoot a ∧ (Polynomial.derivative P).IsRoot a := by
  constructor
  · rintro ⟨Q, rfl⟩
    constructor
    · simp [Polynomial.IsRoot]
    · -- derivative of (X - C a)^2 * Q
      have hderiv : Polynomial.derivative ((X - C a) ^ 2 * Q) =
          C 2 * (X - C a) * Q + (X - C a) ^ 2 * Polynomial.derivative Q := by
        rw [Polynomial.derivative_mul]
        have hpow : Polynomial.derivative ((X - C a) ^ 2) = C 2 * (X - C a) := by
          simp [Polynomial.derivative_pow]
        rw [hpow]
      rw [hderiv]
      simp [Polynomial.IsRoot]
  · rintro ⟨hP, hD⟩
    obtain ⟨Q, hQ⟩ := (X_sub_C_dvd_iff_isRoot P a).mpr hP
    subst P
    have hderiv : Polynomial.derivative ((X - C a) * Q) =
        Q + (X - C a) * Polynomial.derivative Q := by
      rw [Polynomial.derivative_mul]
      simp
    rw [hderiv] at hD
    have hQa : Q.IsRoot a := by
      simpa [Polynomial.IsRoot] using hD
    obtain ⟨R, hR⟩ := (X_sub_C_dvd_iff_isRoot Q a).mpr hQa
    refine ⟨R, ?_⟩
    rw [hR]
    ring

/-- For nonzero `P`, its root multiplicity at `a` is positive iff `a` is a root. -/
theorem rootMultiplicity_pos_iff {F : Type*} [Field F] {P : F[X]} (hP : P ≠ 0)
    (a : F) : 0 < P.rootMultiplicity a ↔ P.IsRoot a :=
  Polynomial.rootMultiplicity_pos hP

/-- For nonzero `P`, `P` has a multiple root at `a` iff `P(a) = P'(a) = 0`. -/
theorem rootMultiplicity_ge_two_iff {F : Type*} [Field F] {P : F[X]} (hP : P ≠ 0)
    (a : F) : 2 ≤ P.rootMultiplicity a ↔ P.IsRoot a ∧ (Polynomial.derivative P).IsRoot a := by
  rw [← sq_dvd_iff_isRoot_derivative]
  exact Polynomial.le_rootMultiplicity_iff hP

/-- For nonzero `P`, `P` has a simple root at `a` iff `a` is a root and
`P'(a) ≠ 0`. -/
theorem rootMultiplicity_eq_one_iff {F : Type*} [Field F] {P : F[X]} (hP : P ≠ 0)
    (a : F) : P.rootMultiplicity a = 1 ↔ P.IsRoot a ∧ ¬ (Polynomial.derivative P).IsRoot a := by
  have hpos := rootMultiplicity_pos_iff hP a
  have htwo := rootMultiplicity_ge_two_iff hP a
  constructor
  · intro h
    have hr : P.IsRoot a := hpos.mp (by omega)
    refine ⟨hr, ?_⟩
    intro hd
    have h2 := htwo.mpr ⟨hr, hd⟩
    omega
  · rintro ⟨hr, hd⟩
    have hpos' : 0 < P.rootMultiplicity a := hpos.mpr hr
    have hnot2 : ¬ 2 ≤ P.rootMultiplicity a := fun h => hd (htwo.mp h).2
    omega

end PolynomialRootDerivative
