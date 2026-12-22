import Mathlib.Tactic

namespace ECDLP.R273

/-- Bulletproofs Inner-Product Argument (IPA) 2-to-1 vector-commitment folding identity:
    `(u*a1 + v*a2) • (v • G1 + u • G2) = (u*v) • (a1 • G1 + a2 • G2) + u^2 • (a1 • G2) + v^2 • (a2 • G1)`. -/
theorem ipa_vector_fold {G : Type*} [AddCommGroup G]
    (G1 G2 : G) (a1 a2 u v : ℤ) :
    (u * a1 + v * a2) • (v • G1 + u • G2) =
      (u * v) • (a1 • G1 + a2 • G2) + (u ^ 2) • (a1 • G2) + (v ^ 2) • (a2 • G1) := by
  rw [smul_add, smul_add, add_zsmul, add_zsmul,
      ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
      ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
  have h1 : (u * a1) * v = (u * v) * a1 := by ring
  have h2 : (v * a2) * v = v ^ 2 * a2 := by ring
  have h3 : (u * a1) * u = u ^ 2 * a1 := by ring
  have h4 : (v * a2) * u = (u * v) * a2 := by ring
  rw [h1, h2, h3, h4]
  abel

end ECDLP.R273
