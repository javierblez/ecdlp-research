import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B07F_1

/-- Iterated action of an eigenvalue endomorphism `ψ(Q) = p • Q`: `ψ^[n](Q) = (p^n) • Q`. -/
theorem end_iter_eigen {G : Type*} [AddCommGroup G] (psi : G →+ G) (Q : G) (p : ℤ)
    (heig : psi Q = p • Q) :
    ∀ n : ℕ, psi^[n] Q = (p ^ n) • Q
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply', end_iter_eigen psi Q p heig n, map_zsmul, heig, ← mul_zsmul, pow_succ]

/-- 4-dimensional GLV-GLS scalar multiplication on `G_2` of `k = 12` `j = 0` pairing curves:
    if `r ∣ (k0 + k1*p + k2*p^2 + k3*p^3) - k` and `r • Q = 0`, then
    `k0•Q + k1•ψ(Q) + k2•ψ^2(Q) + k3•ψ^3(Q) = k•Q`. -/
theorem gls4d_scalar_reconstruct {G : Type*} [AddCommGroup G] (psi : G →+ G)
    (Q : G) (r p k k0 k1 k2 k3 : ℤ)
    (heig : psi Q = p • Q)
    (hord : r • Q = 0)
    (hcong : r ∣ (k0 + k1 * p + k2 * p ^ 2 + k3 * p ^ 3) - k) :
    k0 • Q + k1 • psi^[1] Q + k2 • psi^[2] Q + k3 • psi^[3] Q = k • Q := by
  rw [end_iter_eigen psi Q p heig 1, end_iter_eigen psi Q p heig 2, end_iter_eigen psi Q p heig 3]
  simp only [pow_one, ← mul_zsmul, ← add_zsmul]
  rcases hcong with ⟨q, hq⟩
  have hk : k0 + k1 * p + k2 * p ^ 2 + k3 * p ^ 3 = k + q * r := by linarith
  rw [hk, add_zsmul, mul_zsmul, hord, zsmul_zero, add_zero]

/-- Exact cyclotomic `k = 12` Frobenius relations on `G_2`: whenever `r ∣ (p^4 - p^2 + 1)` and `r•Q = 0`,
    we have `ψ^4(Q) - ψ^2(Q) + Q = 0` and `ψ^6(Q) = -Q`. -/
theorem gls4d_cyclotomic_and_order12 {G : Type*} [AddCommGroup G] (psi : G →+ G)
    (Q : G) (r p : ℤ)
    (heig : psi Q = p • Q) (hord : r • Q = 0) (hphi12 : r ∣ p ^ 4 - p ^ 2 + 1) :
    psi^[4] Q - psi^[2] Q + Q = 0 ∧ psi^[6] Q = -Q := by
  rcases hphi12 with ⟨q, hq⟩
  constructor
  · rw [end_iter_eigen psi Q p heig 4, end_iter_eigen psi Q p heig 2]
    have h1 : (p ^ 4) • Q - (p ^ 2) • Q + Q = (p ^ 4 - p ^ 2 + 1) • Q := by
      have : Q = (1 : ℤ) • Q := (one_zsmul Q).symm
      conv_lhs => rhs; rw [this]
      simp only [sub_eq_add_neg, ← neg_zsmul, ← add_zsmul]
    rw [h1, hq, mul_comm, mul_zsmul, hord, zsmul_zero]
  · rw [end_iter_eigen psi Q p heig 6]
    have h6 : p ^ 6 = -1 + ((p ^ 2 + 1) * q) * r := by
      calc
        p ^ 6 = -1 + (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) := by ring
        _ = -1 + (p ^ 2 + 1) * (r * q) := by rw [hq]
        _ = -1 + ((p ^ 2 + 1) * q) * r := by ring
    rw [h6, add_zsmul, neg_zsmul, one_zsmul, mul_zsmul, hord, zsmul_zero, add_zero]

end B07F_1
