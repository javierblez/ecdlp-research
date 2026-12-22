import Mathlib.Tactic

namespace ECDLP.R279

/-- Additive and doubling walk-step invariants for Pollard r-adding walks:
    `R + S = (a + u) • P + (b + v) • Q` and `2 • R = (2*a) • P + (2*b) • Q`. -/
theorem pollard_walk_step_inv {G : Type*} [AddCommGroup G]
    (P Q R S : G) (a b u v : ℤ)
    (hR : R = a • P + b • Q)
    (hS : S = u • P + v • Q) :
    (R + S = (a + u) • P + (b + v) • Q) ∧
    ((2 : ℤ) • R = (2 * a) • P + (2 * b) • Q) := by
  refine ⟨?_, ?_⟩
  · rw [hR, hS, add_zsmul, add_zsmul]; abel
  · rw [hR, smul_add, mul_zsmul, mul_zsmul]

end ECDLP.R279
