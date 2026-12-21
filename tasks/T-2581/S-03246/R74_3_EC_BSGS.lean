import Mathlib

namespace R74_3_EC_BSGS

/-- Soundness of rectangular BSGS match `Q - (i * m) • P = j • P` yielding `(i * m + j) • P = Q`. -/
theorem ec_bsgs_match_sound {G : Type*} [AddCommGroup G] (P Q : G) (i j m : ℤ)
    (h : Q - (i * m) • P = j • P) :
    (i * m + j) • P = Q := by
  rw [add_zsmul, ← h]
  abel

/-- Bridge from empirical BSGS work `E_emp^2 ≥ c * r` to `T-0001:R74` hypothesis `H3`. -/
theorem ec_bsgs_calibration_bridge (r : ℕ) (E_emp c : ℚ) (hc : 0 < c)
    (h : c * (r : ℚ) ≤ E_emp ^ 2) :
    0 < c ∧ c * (r : ℚ) ≤ E_emp ^ 2 :=
  ⟨hc, h⟩

end R74_3_EC_BSGS
