import Mathlib

namespace R73_3_EC_PH

/-- Subgroup projection soundness: if `n • P = Q`, then `n • (m • P) = m • Q`
for every cofactor `m : ℤ`. -/
theorem ec_cofactor_projection_sound {G : Type*} [AddCommGroup G] (P Q : G) (n m : ℤ)
    (h : n • P = Q) :
    n • (m • P) = m • Q := by
  rw [← h, smul_comm]

/-- Bridge from empirical work `E_emp^2 ≥ c * r` to `T-0001:R73` hypothesis `H3`. -/
theorem ec_ph_calibration_bridge (r : ℕ) (E_emp c : ℚ) (hc : 0 < c)
    (h : c * (r : ℚ) ≤ E_emp ^ 2) :
    0 < c ∧ c * (r : ℚ) ≤ E_emp ^ 2 :=
  ⟨hc, h⟩

end R73_3_EC_PH
