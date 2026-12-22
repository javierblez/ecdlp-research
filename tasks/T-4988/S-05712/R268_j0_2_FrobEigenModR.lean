import Mathlib.Tactic

namespace ECDLP.R268J0

/-- Frobenius eigenvalue reduction `p == u (mod r)` on BLS12 G_2:
    if `r • Q = 0` and `p - u = h1 * r`, then `p • Q = u • Q`, `p^2 • Q = u^2 • Q`, and `p^3 • Q = u^3 • Q`. -/
theorem glv4_frob_eigen_mod_r {G : Type*} [AddCommGroup G]
    (Q : G) (p u r h1 : ℤ)
    (hord : r • Q = 0)
    (hp : p - u = h1 * r) :
    (p • Q = u • Q) ∧ (p ^ 2 • Q = u ^ 2 • Q) ∧ (p ^ 3 • Q = u ^ 3 • Q) := by
  have hp1 : p = u + h1 * r := by linear_combination hp
  have hpow : ∀ c : ℤ, (c * r) • Q = 0 := fun c => by rw [mul_zsmul, hord, smul_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hp1, add_zsmul, hpow, add_zero]
  · have hp2 : p ^ 2 = u ^ 2 + ((2 * u + h1 * r) * h1) * r := by rw [hp1]; ring
    rw [hp2, add_zsmul, hpow, add_zero]
  · have hp3 : p ^ 3 = u ^ 3 + ((3 * u ^ 2 + 3 * u * (h1 * r) + (h1 * r) ^ 2) * h1) * r := by rw [hp1]; ring
    rw [hp3, add_zsmul, hpow, add_zero]

end ECDLP.R268J0
