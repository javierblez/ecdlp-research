import Mathlib.Tactic

namespace ECDLP.R294

/-- Pollard's Rho three-branch walk transitions preserve `(a, b)` linear-combination invariant `R = a • P + b • Q`. -/
theorem rho_walk_invariant {G : Type*} [AddCommGroup G]
    (P Q R : G) (a b : ℤ) (h : R = a • P + b • Q) :
    (R + P = (a + 1) • P + b • Q) ∧
    (R + Q = a • P + (b + 1) • Q) ∧
    ((2 : ℤ) • R = (2 * a) • P + (2 * b) • Q) := by
  subst h
  refine ⟨?_, ?_, ?_⟩
  · rw [add_zsmul, one_zsmul]; abel
  · rw [add_zsmul, one_zsmul]; abel
  · rw [smul_add, ← mul_zsmul, ← mul_zsmul]

end ECDLP.R294
