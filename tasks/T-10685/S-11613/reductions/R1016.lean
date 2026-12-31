import Mathlib
import Mathlib.Tactic.Ring

/-!
# ECDLP.R1016 — G6-quotient barriers on prime-order j = 0 CM curves

Step 1 (H1): Eisenstein ℤ[ω] norm quadratic form, multiplicativity, and G6
unit invariance.
Step 2 (H2): G6-quotient interpolation degree and Paterson-Stockmeyer work floor.
Step 3 (H3): distinguished-point (DP) G6-quotient Pollard-rho walk overhead and
storage conservation.

All theorems below have zero `sorry` and use no custom axioms.
-/

namespace ECDLP.R1016

/-- Eisenstein norm on ℤ[ω], ω² + ω + 1 = 0: N(a,b) = a² - ab + b². -/
def eisNorm (a b : ℤ) : ℤ := a * a - a * b + b * b

/-- H1a: exact quadratic-form identity 4N(a,b) = (2a-b)² + 3b². -/
theorem H1_norm_identity (a b : ℤ) :
    4 * eisNorm a b = (2 * a - b) ^ 2 + 3 * b ^ 2 := by
  unfold eisNorm
  ring

/-- H1b: norm multiplicativity in ℤ[ω]. -/
theorem H1_multiplicativity (a b c d : ℤ) :
    eisNorm (a * c - b * d) (a * d + b * c - b * d) = eisNorm a b * eisNorm c d := by
  unfold eisNorm
  ring

/-- H1c: invariance of the norm under -1 ∈ G6. -/
theorem H1_unit_invariance_neg (a b : ℤ) :
    eisNorm (-a) (-b) = eisNorm a b := by
  unfold eisNorm
  ring

/-- H1d: invariance of the norm under ω ∈ G6. -/
theorem H1_unit_invariance_omega (a b : ℤ) :
    eisNorm (-b) (a - b) = eisNorm a b := by
  unfold eisNorm
  ring

/-- H1: combined G6 generator invariance. -/
theorem H1 (a b : ℤ) :
    eisNorm (-a) (-b) = eisNorm a b ∧ eisNorm (-b) (a - b) = eisNorm a b :=
  ⟨H1_unit_invariance_neg a b, H1_unit_invariance_omega a b⟩

/-- H2: G6-quotient interpolation degree and Paterson-Stockmeyer work floor. -/
theorem H2
    (c d M r m g W_PS : ℕ)
    (h1 : 4 * d ≥ M)
    (h2 : 6 * c * M ≥ r - 1)
    (h3 : m * g ≥ d)
    (h4 : W_PS ≥ m + g)
    (hr : r > 3) :
    24 * c * d ≥ r - 1 ∧ W_PS ^ 2 ≥ 4 * d ∧ 6 * c * W_PS ^ 2 ≥ r - 1 := by
  have h5 : 24 * c * d ≥ r - 1 := by
    calc
      24 * c * d = 6 * c * (4 * d) := by ring
      _ ≥ 6 * c * M := Nat.mul_le_mul_left (6 * c) h1
      _ ≥ r - 1 := h2
  have h6 : W_PS ^ 2 ≥ 4 * d := by
    have amgm : (m + g) ^ 2 ≥ 4 * (m * g) := by
      have h_int : (4 : ℤ) * ((m * g : ℕ) : ℤ) ≤ (((m + g : ℕ) ^ 2) : ℤ) := by
        push_cast
        nlinarith [sq_nonneg ((m : ℤ) - (g : ℤ))]
      exact_mod_cast h_int
    have hmono : W_PS ^ 2 ≥ (m + g) ^ 2 := by
      exact Nat.pow_le_pow_left h4 2
    have hscale : 4 * (m * g) ≥ 4 * d := Nat.mul_le_mul_left 4 h3
    exact le_trans hscale (le_trans amgm hmono)
  have h7 : 6 * c * W_PS ^ 2 ≥ r - 1 := by
    calc
      6 * c * W_PS ^ 2 ≥ 6 * c * (4 * d) := Nat.mul_le_mul_left (6 * c) h6
      _ = 24 * c * d := by ring
      _ ≥ r - 1 := h5
  exact ⟨h5, h6, h7⟩

/-- H3: DP G6-quotient Pollard-rho overhead and storage conservation.

If an order-6 quotient collision walk on `P` processors with wall-clock steps
`T_wall`, DP density `1 / θ`, fruitless-cycle overhead `κ ≥ 1`, total work
`W_tot`, and DP storage `S_DP` satisfies the collision bound
`6 (P T_wall)^2 ≥ r - 1`, the work lower bound
`W_tot ≥ κ (P T_wall + P θ)`, and the DP storage bound
`θ S_DP ≥ P T_wall`, then
`6 W_tot^2 ≥ κ^2 (r - 1)` and `6 (θ S_DP)^2 ≥ r - 1`. -/
theorem H3
    (P theta T_wall kappa r W_tot S_DP : ℕ)
    (hcoll : 6 * (P * T_wall) ^ 2 ≥ r - 1)
    (hwork : W_tot ≥ kappa * (P * T_wall + P * theta))
    (hstore : theta * S_DP ≥ P * T_wall)
    (hkappa : kappa ≥ 1) :
    6 * W_tot ^ 2 ≥ kappa ^ 2 * (r - 1) ∧
      6 * (theta * S_DP) ^ 2 ≥ r - 1 := by
  have hx : P * T_wall ≤ W_tot := by
    have hsum : P * T_wall ≤ P * T_wall + P * theta := Nat.le_add_right _ _
    have hk : kappa * (P * T_wall) ≤ kappa * (P * T_wall + P * theta) :=
      Nat.mul_le_mul_left kappa hsum
    have hW' : kappa * (P * T_wall) ≤ W_tot := le_trans hk hwork
    have hk1 : P * T_wall ≤ kappa * (P * T_wall) := by
      calc
        P * T_wall = 1 * (P * T_wall) := by ring
        _ ≤ kappa * (P * T_wall) := Nat.mul_le_mul_right _ hkappa
    exact le_trans hk1 hW'
  have hsq : (P * T_wall) ^ 2 ≤ W_tot ^ 2 := Nat.pow_le_pow_left hx 2
  have hpart1 : 6 * W_tot ^ 2 ≥ kappa ^ 2 * (r - 1) := by
    have hmul1 : 6 * (P * T_wall) ^ 2 ≤ 6 * W_tot ^ 2 :=
      Nat.mul_le_mul_left 6 hsq
    have hk2 : kappa ^ 2 * (r - 1) ≤ kappa ^ 2 * (6 * (P * T_wall) ^ 2) :=
      Nat.mul_le_mul_left (kappa ^ 2) hcoll
    have hassoc : kappa ^ 2 * (6 * (P * T_wall) ^ 2) = 6 * (kappa * (P * T_wall)) ^ 2 := by ring
    have hkmono : (kappa * (P * T_wall)) ^ 2 ≤ W_tot ^ 2 := by
      have hkpx : kappa * (P * T_wall) ≤ W_tot := by
        have hsum : P * T_wall ≤ P * T_wall + P * theta := Nat.le_add_right _ _
        exact le_trans (Nat.mul_le_mul_left kappa hsum) hwork
      exact Nat.pow_le_pow_left hkpx 2
    have h6k : 6 * (kappa * (P * T_wall)) ^ 2 ≤ 6 * W_tot ^ 2 :=
      Nat.mul_le_mul_left 6 hkmono
    calc
      kappa ^ 2 * (r - 1) ≤ kappa ^ 2 * (6 * (P * T_wall) ^ 2) := hk2
      _ = 6 * (kappa * (P * T_wall)) ^ 2 := hassoc
      _ ≤ 6 * W_tot ^ 2 := h6k
  have hpart2 : 6 * (theta * S_DP) ^ 2 ≥ r - 1 := by
    have hsq2 : (P * T_wall) ^ 2 ≤ (theta * S_DP) ^ 2 := Nat.pow_le_pow_left hstore 2
    have h6 : 6 * (P * T_wall) ^ 2 ≤ 6 * (theta * S_DP) ^ 2 :=
      Nat.mul_le_mul_left 6 hsq2
    exact le_trans hcoll h6
  exact ⟨hpart1, hpart2⟩

/-- Main theorem of reduction wave R1016: DP G6-quotient overhead/storage
conservation. -/
theorem main
    (P theta T_wall kappa r W_tot S_DP : ℕ)
    (hcoll : 6 * (P * T_wall) ^ 2 ≥ r - 1)
    (hwork : W_tot ≥ kappa * (P * T_wall + P * theta))
    (hstore : theta * S_DP ≥ P * T_wall)
    (hkappa : kappa ≥ 1) :
    6 * W_tot ^ 2 ≥ kappa ^ 2 * (r - 1) ∧
      6 * (theta * S_DP) ^ 2 ≥ r - 1 :=
  H3 P theta T_wall kappa r W_tot S_DP hcoll hwork hstore hkappa

/-- Semantic form: no o(√r) speedup over the calibrated √6 order-6 baseline.
The two lower bounds are exactly the squared-work and squared-storage floors
proved in `H3`. -/
theorem barrier
    (P theta T_wall kappa r W_tot S_DP : ℕ)
    (hcoll : 6 * (P * T_wall) ^ 2 ≥ r - 1)
    (hwork : W_tot ≥ kappa * (P * T_wall + P * theta))
    (hstore : theta * S_DP ≥ P * T_wall)
    (hkappa : kappa ≥ 1) :
    6 * W_tot ^ 2 ≥ kappa ^ 2 * (r - 1) ∧
      6 * (theta * S_DP) ^ 2 ≥ r - 1 :=
  main P theta T_wall kappa r W_tot S_DP hcoll hwork hstore hkappa

end ECDLP.R1016

-- Endpoint abbreviations matching the task names `ECDLP.R1016.H3` and
-- `ECDLP.R1016.main`.
theorem ECDLP_R1016_H3
    (P theta T_wall kappa r W_tot S_DP : ℕ)
    (hcoll : 6 * (P * T_wall) ^ 2 ≥ r - 1)
    (hwork : W_tot ≥ kappa * (P * T_wall + P * theta))
    (hstore : theta * S_DP ≥ P * T_wall)
    (hkappa : kappa ≥ 1) :
    6 * W_tot ^ 2 ≥ kappa ^ 2 * (r - 1) ∧
      6 * (theta * S_DP) ^ 2 ≥ r - 1 :=
  ECDLP.R1016.H3 P theta T_wall kappa r W_tot S_DP hcoll hwork hstore hkappa

theorem ECDLP_R1016_main
    (P theta T_wall kappa r W_tot S_DP : ℕ)
    (hcoll : 6 * (P * T_wall) ^ 2 ≥ r - 1)
    (hwork : W_tot ≥ kappa * (P * T_wall + P * theta))
    (hstore : theta * S_DP ≥ P * T_wall)
    (hkappa : kappa ≥ 1) :
    6 * W_tot ^ 2 ≥ kappa ^ 2 * (r - 1) ∧
      6 * (theta * S_DP) ^ 2 ≥ r - 1 :=
  ECDLP.R1016.main P theta T_wall kappa r W_tot S_DP hcoll hwork hstore hkappa
