import Mathlib

namespace R94_1_ShamirStep

/-- Exact Shamir simultaneous double-and-add step soundness in any `AddCommGroup`:
`2 • (a • P + b • Q) + (c • P + d • Q) = (2 * a + c) • P + (2 * b + d) • Q`. -/
theorem shamir_simultaneous_step {G : Type*} [AddCommGroup G] (P Q : G) (a b c d : ℤ) :
    (2 : ℤ) • (a • P + b • Q) + (c • P + d • Q) = (2 * a + c) • P + (2 * b + d) • Q := by
  rw [smul_add, smul_smul, smul_smul, add_zsmul, add_zsmul]
  abel

/-- GLV specialization with `Q = phi P = lam • P`: each simultaneous step advances
`(2 * a + c) • P + (2 * b + d) • phi P`. -/
theorem glv_shamir_step_sound {G : Type*} [AddCommGroup G] (P : G) (phi : G →+ G) (a b c d : ℤ) :
    (2 : ℤ) • (a • P + b • phi P) + (c • P + d • phi P) =
      (2 * a + c) • P + (2 * b + d) • phi P :=
  shamir_simultaneous_step P (phi P) a b c d

end R94_1_ShamirStep
