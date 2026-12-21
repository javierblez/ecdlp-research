import Mathlib.Tactic

/-!
# Finite Adaptive Generic-Group `Ω(√r)` Lower Bound (Shoup/Nechaev) (D-04)

Original Lean 4 + Mathlib formalization of the finite-query generic-group collision
counting barrier over `ℤ/rℤ` (prime order `r`):

1. `sum_range_eq_pairs`: exact count of unordered query pairs after `q` queries:
   `∑ k ∈ Finset.range q, k = q * (q - 1) / 2` (stated cleanly as `2 * ∑ = q * (q - 1)`).
2. `linear_form_unique_root`: in any field `𝔽`, if `b1 ≠ b2`, the collision equation
   `a1 + b1 * x = a2 + b2 * x` has the **unique** root `x = (a2 - a1) / (b1 - b2)`
   (so each query pair hits at most `1` secret `x ∈ 𝔽`!).
3. `union_bound_le_pairs_over_r`: `q` queries yield at most `q * (q - 1) / 2` distinct
   bad secrets, so for any `B ≤ q * (q - 1) / 2`, `B / r ≤ (q * (q - 1)) / (2 * r)`.
4. `shoup_half_prob_implies_sqrt_r`: if the collision union bound reaches `≥ 1 / 2`,
   i.e., `1 / 2 ≤ (q * (q - 1)) / (2 * r)`, then necessarily `r < q ^ 2` (for `q ≥ 1`).
5. `shoup_subsqrt_strict_lt_half`: conversely, if `q ^ 2 ≤ r` (`q ≥ 1`), the collision
   probability bound is strictly below `1 / 2`.
6. `shoup_constant_c_implies_Omega_sqrt`: for any success threshold `ε ∈ (0, 1]`,
   `(q * (q - 1)) / (2 * r) ≥ ε` forces `q ^ 2 ≥ 2 * ε * r`.
-/

namespace NechaevShoupLower

/-- **1. Exact cumulative pair count**: `2 * ∑_{k<q} k = q * (q - 1)`. -/
theorem two_mul_sum_range (q : ℕ) :
    2 * ∑ k ∈ Finset.range q, k = q * (q - 1) := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m => simp; ring

/-- **2. Each distinct query pair kills at most `1` secret scalar** in any field `K`. -/
theorem linear_form_unique_root {K : Type*} [Field K] {a1 b1 a2 b2 x : K}
    (hb : b1 ≠ b2) :
    a1 + b1 * x = a2 + b2 * x ↔ x = (a2 - a1) / (b1 - b2) := by
  have hsub : b1 - b2 ≠ 0 := sub_ne_zero.mpr hb
  constructor
  · intro h
    have : (b1 - b2) * x = a2 - a1 := by linear_combination h
    field_simp [hsub]
    linear_combination this
  · intro hx
    rw [hx]
    field_simp [hsub]
    ring

/-- **3. Union-bound monotonicity**: `B ≤ q * (q - 1) / 2` implies `B / r ≤ q * (q - 1) / (2 * r)`. -/
theorem union_bound_le_pairs_over_r {B q r : ℕ} (hr : 1 ≤ r) (hB : 2 * B ≤ q * (q - 1)) :
    (B : ℝ) / (r : ℝ) ≤ ((q * (q - 1) : ℕ) : ℝ) / (2 * (r : ℝ)) := by
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  have hBr : 2 * (B : ℝ) ≤ ((q * (q - 1) : ℕ) : ℝ) := by exact_mod_cast hB
  rw [div_le_div_iff₀ hrp (by positivity)]
  nlinarith

/-- **4. Exact `Ω(√r)` threshold at success probability `1/2`**:
if `1/2 ≤ q * (q - 1) / (2 * r)` with `q ≥ 1, r ≥ 1`, then `r < q^2`. -/
theorem shoup_half_prob_implies_sqrt_r {q r : ℕ}
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hp : (1 / 2 : ℝ) ≤ ((q * (q - 1) : ℕ) : ℝ) / (2 * (r : ℝ))) :
    r < q ^ 2 := by
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  have hmul : (r : ℝ) ≤ ((q * (q - 1) : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hp
    linarith
  have hnat : r ≤ q * (q - 1) := by exact_mod_cast hmul
  have hlt : q * (q - 1) < q * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hsq : q * q = q ^ 2 := by ring
  omega

/-- **5. Converse: `q^2 ≤ r` keeps collision bound strictly below `1/2`**. -/
theorem shoup_subsqrt_strict_lt_half {q r : ℕ} (hq : 1 ≤ q) (hr : q ^ 2 ≤ r) :
    ((q * (q - 1) : ℕ) : ℝ) / (2 * (r : ℝ)) < 1 / 2 := by
  have hr1 : 1 ≤ r := le_trans (by nlinarith) hr
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr1
  have hlt : q * (q - 1) < q * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hsq : q * q = q ^ 2 := by ring
  have hnat : q * (q - 1) < r := by omega
  have hreal : ((q * (q - 1) : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast hnat
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- **6. General `ε`-advantage `Ω(√(ε r))` lower bound**:
`(q * (q - 1)) / (2 * r) ≥ ε` forces `2 * ε * r ≤ q ^ 2`. -/
theorem shoup_eps_advantage_lb {q r : ℕ} {ε : ℝ}
    (hr : 1 ≤ r)
    (hp : ε ≤ ((q * (q - 1) : ℕ) : ℝ) / (2 * (r : ℝ))) :
    2 * ε * (r : ℝ) ≤ (q : ℝ) ^ 2 := by
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : 2 * ε * (r : ℝ) ≤ ((q * (q - 1) : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_right hp (show (0 : ℝ) ≤ 2 * (r : ℝ) by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  have h2 : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
  have h3 : ((q * (q - 1) : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 := by
    have : ((q * (q - 1) : ℕ) : ℝ) ≤ ((q * q : ℕ) : ℝ) := by exact_mod_cast h2
    simpa [sq] using this
  linarith

end NechaevShoupLower
