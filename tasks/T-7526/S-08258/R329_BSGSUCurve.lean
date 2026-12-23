import Mathlib.Tactic

namespace ECDLP.R329

private theorem amgm_sq_nat (x y : ℕ) : 4 * x * y ≤ (x + y) ^ 2 := by
  have hsq : (0 : ℤ) ≤ ((x : ℤ) - y) ^ 2 := sq_nonneg _
  have h' : (4 : ℤ) * x * y ≤ ((x : ℤ) + y) ^ 2 := by nlinarith
  exact_mod_cast h'

/-- BSGS space-time AM-GM: `r ≤ M*L` implies `(M + L)^2 ≥ 4r`, giving the
`sqrt(2r)` optimum at `M = sqrt(r/2)` (`alpha = sqrt(1/2)`). -/
theorem bsgs_ucurve_amgm (r M L : ℕ) (h : r ≤ M * L) :
    4 * r ≤ (M + L) ^ 2 := by
  calc
    4 * r ≤ 4 * (M * L) := Nat.mul_le_mul_left 4 h
    _ = 4 * M * L := by ring
    _ ≤ (M + L) ^ 2 := amgm_sq_nat M L

/-- Memory-constrained degradation: with positive table size `M`, covering
`r` exponents in `L` giant steps requires at least `r / M` giant steps. -/
theorem bsgs_ucurve_degradation (r M L : ℕ) (hM : 0 < M)
    (h : r ≤ M * L) : r / M ≤ L := by
  have hlt : r / M < L + 1 := by
    rw [Nat.div_lt_iff_lt_mul hM]
    calc
      r ≤ M * L := h
      _ < M * (L + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self L) hM
      _ = (L + 1) * M := by ring
  exact Nat.lt_succ_iff.mp hlt

/-- Concrete 24-bit curve parameter bit lengths and generator curve equation. -/
theorem bsgs_ucurve_concrete_params :
    (2 ^ 23 < 8389519 ∧ 8389519 < 2 ^ 24) ∧
    (2 ^ 23 < 8392207 ∧ 8392207 < 2 ^ 24) ∧
    ((2 : ℤ) ^ 2 = (1 : ℤ) ^ 3 + 3) := by
  norm_num

/-- Concrete worst-case AM-GM certificates for the seven sweep table sizes
with `L_max = 46366, 23183, 11592, 5796, 2898, 1449, 725` and
`r = 8392207`. -/
theorem bsgs_ucurve_concrete_ratios :
    4 * 8392207 ≤ (181 + 46366) ^ 2 ∧
    4 * 8392207 ≤ (362 + 23183) ^ 2 ∧
    4 * 8392207 ≤ (724 + 11592) ^ 2 ∧
    4 * 8392207 ≤ (1448 + 5796) ^ 2 ∧
    4 * 8392207 ≤ (2896 + 2898) ^ 2 ∧
    4 * 8392207 ≤ (5793 + 1449) ^ 2 ∧
    4 * 8392207 ≤ (11587 + 725) ^ 2 := by
  norm_num

/-- Packaged U-curve support facts. -/
theorem main (r M L : ℕ) (hM : 0 < M) (h : r ≤ M * L) :
    (4 * r ≤ (M + L) ^ 2) ∧ (r / M ≤ L) ∧
    (2 ^ 23 < 8389519 ∧ 8389519 < 2 ^ 24) ∧
    (4 * 8392207 ≤ (2896 + 2898) ^ 2) := by
  exact ⟨bsgs_ucurve_amgm r M L h,
    bsgs_ucurve_degradation r M L hM h,
    bsgs_ucurve_concrete_params.1,
    bsgs_ucurve_concrete_ratios.2.2.2.2.1⟩

end ECDLP.R329
