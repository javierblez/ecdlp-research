import Mathlib.Tactic

namespace ECDLP.R315

/-- Joux 1-round tripartite Diffie-Hellman key agreement completeness from bilinear pairing `e`. -/
theorem joux_tripartite_dh {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (e : G1 → G2 → GT) (P : G1) (Q : G2) (a b c : ℤ)
    (hbil : ∀ u v : ℤ, e (u • P) (v • Q) = (u * v) • e P Q) :
    (c • e (a • P) (b • Q) = a • e (b • P) (c • Q)) ∧
    (a • e (b • P) (c • Q) = b • e (c • P) (a • Q)) := by
  constructor
  · rw [hbil a b, hbil b c, ← mul_zsmul, ← mul_zsmul]; congr 1; ring
  · rw [hbil b c, hbil c a, ← mul_zsmul, ← mul_zsmul]; congr 1; ring

end ECDLP.R315
