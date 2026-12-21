import Mathlib

namespace R72_3_EC_Rho

/-- In any additive group `G`, if `[a1]P + [b1]Q = [a2]P + [b2]Q`, then
`[a1 - a2]P = [b2 - b1]Q`. -/
theorem ec_rho_collision_diff {G : Type*} [AddCommGroup G] (P Q : G) (a1 b1 a2 b2 : ℤ)
    (hcoll : a1 • P + b1 • Q = a2 • P + b2 • Q) :
    (a1 - a2) • P = (b2 - b1) • Q := by
  have h2 : (a1 • P + b1 • Q) - (a2 • P + b1 • Q) = (a2 • P + b2 • Q) - (a2 • P + b1 • Q) :=
    congrArg (fun x => x - (a2 • P + b1 • Q)) hcoll
  have hl : (a1 • P + b1 • Q) - (a2 • P + b1 • Q) = a1 • P - a2 • P := by abel
  have hr : (a2 • P + b2 • Q) - (a2 • P + b1 • Q) = b2 • Q - b1 • Q := by abel
  rw [hl, hr] at h2
  calc
    (a1 - a2) • P = a1 • P - a2 • P := by rw [sub_zsmul]; abel
    _ = b2 • Q - b1 • Q := h2
    _ = (b2 - b1) • Q := by rw [sub_zsmul]; abel

/-- Bridge from empirical ratio `E_emp^2 ≥ c * r` to `T-0001:R72` hypothesis `H3`. -/
theorem ec_rho_sqrt_r_lower_bound (r : ℕ) (E_emp c : ℚ) (hc : 0 < c)
    (h : c * (r : ℚ) ≤ E_emp ^ 2) :
    0 < c ∧ c * (r : ℚ) ≤ E_emp ^ 2 :=
  ⟨hc, h⟩

end R72_3_EC_Rho
