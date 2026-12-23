import Mathlib

namespace ECDLP.R355J0

/-- `ECDLP.R355J0.H2`: the Simplified SWU non-square coverage identity.
For nonzero `Z, u, g1` with `Z` a non-square and `g2 = (Z u^2)^3 g1`,
we have `g1 g2 = Z (Z u^3 g1)^2`, the product `g1 g2` is a non-square,
and exactly one of `g1, g2` is a square in the finite field. -/
theorem H2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (Z u g1 g2 : F) (hZ0 : Z ≠ 0) (hu : u ≠ 0) (hg1 : g1 ≠ 0)
    (hZns : ¬ IsSquare Z)
    (hg2 : g2 = (Z * u ^ 2) ^ 3 * g1) :
    g1 * g2 = Z * (Z * u ^ 3 * g1) ^ 2 ∧
    ¬ IsSquare (g1 * g2) ∧
    (IsSquare g1 ↔ ¬ IsSquare g2) := by
  have hchar : ringChar F ≠ 2 := by
    intro hc
    exact hZns (FiniteField.isSquare_of_char_two hc Z)
  have hid : g1 * g2 = Z * (Z * u ^ 3 * g1) ^ 2 := by
    rw [hg2]
    ring
  have hs0 : Z * u ^ 3 * g1 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero hZ0 (pow_ne_zero 3 hu)) hg1
  have hprod_ns : ¬ IsSquare (g1 * g2) := by
    intro hs
    rw [hid, pow_two] at hs
    have hsq : IsSquare ((Z * u ^ 3 * g1) * (Z * u ^ 3 * g1)) :=
      ⟨Z * u ^ 3 * g1, rfl⟩
    have hnonzero : (Z * u ^ 3 * g1) * (Z * u ^ 3 * g1) ≠ 0 :=
      mul_ne_zero hs0 hs0
    exact hZns (IsSquare.of_mul_right hnonzero hs hsq)
  have h_exact : IsSquare g1 ↔ ¬ IsSquare g2 := by
    constructor
    · intro hg1_sq hg2_sq
      exact hprod_ns (IsSquare.mul hg1_sq hg2_sq)
    · intro hg2_ns
      have hqprod : quadraticChar F (g1 * g2) = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr hprod_ns
      have hqg2 : quadraticChar F g2 = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr hg2_ns
      rw [map_mul, hqg2] at hqprod
      have hqg1 : quadraticChar F g1 = 1 := by omega
      exact (quadraticChar_one_iff_isSquare hg1).mp hqg1
  exact ⟨hid, hprod_ns, h_exact⟩

end ECDLP.R355J0
