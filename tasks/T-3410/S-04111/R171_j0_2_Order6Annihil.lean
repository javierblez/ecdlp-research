import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-!
# R171_j0.2: Order-6 Endomorphism `psi = -phi` Characteristic Annihilation `psi^2(P) - psi(P) + P = 0`
Proves in any `AddCommGroup G` that if `psiP = (-lam) • P`, `psi2P = (lam ^ 2) • P`,
`n • P = 0`, and `lam ^ 2 + lam + 1 = m * n`, then `psi2P - psiP + P = 0`.
-/

theorem g6_order6_annihilation {G : Type*} [AddCommGroup G]
    (P psiP psi2P : G) (lam m n : ℤ)
    (h1 : psiP = (-lam) • P) (h2 : psi2P = (lam ^ 2) • P)
    (hord : n • P = 0) (hchar : lam ^ 2 + lam + 1 = m * n) :
    psi2P - psiP + P = 0 := by
  calc
    psi2P - psiP + P = (lam ^ 2) • P - (-lam) • P + (1 : ℤ) • P := by
      rw [h2, h1, one_zsmul]
    _ = (lam ^ 2) • P + lam • P + (1 : ℤ) • P := by
      rw [neg_zsmul]; abel
    _ = (lam ^ 2 + lam + 1) • P := by
      rw [← add_zsmul, ← add_zsmul]
    _ = (m * n) • P := by rw [hchar]
    _ = m • (n • P) := by rw [mul_zsmul]
    _ = 0 := by rw [hord, zsmul_zero]
