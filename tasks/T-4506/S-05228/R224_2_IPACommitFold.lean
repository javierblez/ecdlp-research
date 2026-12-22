import Mathlib.Tactic

namespace BulletproofIPACommitFold

theorem ipa_commit_fold {G : Type*} [AddCommGroup G]
    (u v a1 a2 : ℤ) (G1 G2 : G) (huv : u * v = 1) :
    (u * a1 + v * a2) • (v • G1 + u • G2) =
    (u ^ 2) • (a1 • G2) + (a1 • G1 + a2 • G2) + (v ^ 2) • (a2 • G1) := by
  have h1 : (u * a1 + v * a2) * v = a1 + v ^ 2 * a2 := by
    linear_combination a1 * huv
  have h2 : (u * a1 + v * a2) * u = u ^ 2 * a1 + a2 := by
    linear_combination a2 * huv
  rw [zsmul_add, ← mul_zsmul, ← mul_zsmul, h1, h2]
  simp only [add_zsmul, mul_zsmul]
  abel

end BulletproofIPACommitFold
