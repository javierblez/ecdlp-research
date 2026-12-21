import Mathlib.Algebra.Group.Basic

/-!
# R168_j0.1: Dual Isogeny [l]-Endomorphism ECDLP Compatibility
Proves in any `AddCommGroup G` that if `phiHat_phi_P = l • P` and `Q = k • P`,
then `k • phiHat_phi_P = l • Q`, ensuring separable `l`-isogenies preserve
discrete-log relations up to multiplication by `l`.
-/

theorem dual_isogeny_ecdlp_compat {G : Type*} [AddCommGroup G]
    (P Q phiHat_phi_P : G) (k l : ℤ)
    (hdual : phiHat_phi_P = l • P) (hQ : Q = k • P) :
    k • phiHat_phi_P = l • Q := by
  rw [hdual, hQ, ← mul_zsmul, ← mul_zsmul, Int.mul_comm]
