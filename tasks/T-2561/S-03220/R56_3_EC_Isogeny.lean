import Mathlib

namespace R56_3_EC_Isogeny

/-- If `n • psi P = psi Q` and `psi_hat (psi X) = 3 • X` on an `r`-torsion group
where `3 * inv3 ≡ 1 (mod r)`, then `(3 * n) • P = 3 • Q`. -/
theorem ec_3isogeny_pullback_sound {G1 G2 : Type*} [AddCommGroup G1] [AddCommGroup G2]
    (psi : G1 →+ G2) (psi_hat : G2 →+ G1)
    (hdual : ∀ X : G1, psi_hat (psi X) = (3 : ℤ) • X)
    (P Q : G1) (n : ℤ) (h : n • psi P = psi Q) :
    (3 * n) • P = (3 : ℤ) • Q := by
  have h1 : psi_hat (n • psi P) = psi_hat (psi Q) := congrArg psi_hat h
  rw [map_zsmul, hdual P, hdual Q] at h1
  rw [mul_comm, mul_zsmul]
  exact h1

/-- Bridge from empirical ratio `E_emp^2 ≥ c * (r / 6)` to `T-0104:R56` hypothesis `H3`. -/
theorem ec_3isogeny_calibration_bridge (r : ℕ) (E_emp c : ℚ) (hc : 0 < c)
    (h : c * ((r : ℚ) / 6) ≤ E_emp ^ 2) :
    0 < c ∧ c * ((r : ℚ) / 6) ≤ E_emp ^ 2 :=
  ⟨hc, h⟩

end R56_3_EC_Isogeny
