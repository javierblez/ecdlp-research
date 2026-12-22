import Mathlib.Tactic

namespace ECDLP.R286

/-- Bulletproofs IPA Pedersen vector commitment folding identity over any `AddCommGroup`. -/
theorem bullet_vec_fold {G : Type*} [AddCommGroup G]
    (G1 G2 : G) (a1 a2 u v : ℤ) :
    (u * a1 + v * a2) • (v • G1 + u • G2) =
      (u * v) • (a1 • G1 + a2 • G2) + (u ^ 2) • (a1 • G2) + (v ^ 2) • (a2 • G1) := by
  rw [smul_add, smul_add, add_zsmul, add_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
      ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
  have h1 : (u * a1 * v) • G1 = (u * v * a1) • G1 := by congr 1; ring
  have h2 : (v * a2 * u) • G2 = (u * v * a2) • G2 := by congr 1; ring
  have h3 : (u * a1 * u) • G2 = (u ^ 2 * a1) • G2 := by congr 1; ring
  have h4 : (v * a2 * v) • G1 = (v ^ 2 * a2) • G1 := by congr 1; ring
  rw [h1, h2, h3, h4]
  abel

end ECDLP.R286
