import Mathlib.Tactic

/-- Bulletproofs IPA 2-to-1 fold:
`(u*a1 + v*a2) • (v•G1 + u•G2) = (u*v)•(a1•G1 + a2•G2) + u^2•(a1•G2) + v^2•(a2•G1)`. -/
theorem ipa_fold_step {G : Type*} [AddCommGroup G]
    (G1 G2 : G) (a1 a2 u v : ℤ) :
    (u * a1 + v * a2) • (v • G1 + u • G2) =
      (u * v) • (a1 • G1 + a2 • G2) + (u ^ 2) • (a1 • G2) + (v ^ 2) • (a2 • G1) := by
  simp only [smul_add, ← mul_zsmul]
  have e1 : (u * a1 + v * a2) * v = u * v * a1 + v ^ 2 * a2 := by ring
  have e2 : (u * a1 + v * a2) * u = u ^ 2 * a1 + u * v * a2 := by ring
  rw [e1, e2, add_zsmul, add_zsmul]
  abel
