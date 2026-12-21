import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring

/-!
# R163_j0.3: GLV Endomorphism Characteristic Annihilation `phi^2(P) + phi(P) + P = 0`
Proves that when `phiP = lam • P`, `phi2P = (lam ^ 2) • P`, `n • P = 0`, and
`lam ^ 2 + lam + 1 = m * n`, the endomorphism satisfies `phi2P + phiP + P = 0`
in any `AddCommGroup G`.
-/

theorem glv_endo_annihilation {G : Type*} [AddCommGroup G] (P phiP phi2P : G) (lam m n : ℤ)
    (hphi : phiP = lam • P) (hphi2 : phi2P = (lam ^ 2) • P)
    (hord : n • P = 0) (hchar : lam ^ 2 + lam + 1 = m * n) :
    phi2P + phiP + P = 0 := by
  calc
    phi2P + phiP + P = (lam ^ 2) • P + lam • P + (1 : ℤ) • P := by
      rw [hphi2, hphi, one_zsmul]
    _ = (lam ^ 2 + lam + 1) • P := by
      rw [← add_zsmul, ← add_zsmul]
    _ = (m * n) • P := by rw [hchar]
    _ = m • (n • P) := by rw [mul_zsmul]
    _ = 0 := by rw [hord, zsmul_zero]
