import Mathlib.Tactic

/-!
# Semaev Summation Polynomial Resultant Exponential Degree Doubling Recurrence

Standalone Lean 4 + Mathlib formalization for `T-3365` (`J0-Semaev-Summation.3`):

1. **Core exponential degree doubling identity over `ℕ`**:
   `∀ {m : ℕ}, 1 ≤ m → 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m`.
2. **Semaev summation polynomial univariate degree recurrence**:
   `semaevDeg m = 2 ^ (m - 2)` for `m ≥ 2`, satisfying `semaevDeg (m + 1) = semaevDeg m + semaevDeg m`
   and exact Sylvester-resultant split-tree invariance
   `semaevDeg k * semaevDeg j = semaevDeg (k + j - 2)` for every split `k, j ≥ 2`.
3. **Macaulay & Bezout degree explosion bounds**:
   - Bezout bound `(semaevDeg m) ^ m = 2 ^ (m * (m - 2))` (strictly super-exponential in `m`),
   - Macaulay regularity bound `macaulayReg m = 1 + m * (semaevDeg m - 1)` strictly increasing,
   - concrete certification across `m ∈ [3, 12]` (`deg ∈ [2, 1024]`, Bezout exponent `m*(m-2) ∈ [3, 120]`).
4. **Explicit `S₃` Semaev polynomial symmetry** over any `CommRing R`:
   full `S₃`-permutation invariance confirming uniform univariate degree `2 = 2^(3 - 2)` in all 3 variables.
-/

namespace SemaevDegreeDoubling

section CoreDoubling

/-- **Core Exponential Degree Doubling Identity**:
for every `m ≥ 1`, `2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m` over `ℕ`. -/
theorem pow_two_doubling {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- Recursive definition of the univariate degree `deg_{x_i}(f_m)` of the `m`-th Semaev
summation polynomial `f_m(x₁, ..., x_m)`: `deg(f₂) = 1`, `deg(f_{m+1}) = deg(f_m) + deg(f_m)`. -/
def semaevDeg : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | m + 3 => semaevDeg (m + 2) + semaevDeg (m + 2)

/-- Exact closed form: for every `m ≥ 2`, `semaevDeg m = 2 ^ (m - 2)`. -/
theorem semaevDeg_eq_pow {m : ℕ} (hm : 2 ≤ m) :
    semaevDeg m = 2 ^ (m - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simp [semaevDeg]
  | succ n ih =>
    have hstep : 2 + (n + 1) = n + 3 := by omega
    rw [hstep]
    simp only [semaevDeg]
    have hprev : n + 2 = 2 + n := by omega
    rw [hprev, ih (by omega)]
    have hge : 1 ≤ n + 1 := by omega
    have hsub1 : 2 + n - 2 = (n + 1) - 1 := by omega
    have hsub2 : n + 3 - 2 = n + 1 := by omega
    rw [hsub1, hsub2]
    exact pow_two_doubling hge

/-- Step doubling recurrence for `m ≥ 2`:
`semaevDeg (m + 1) = semaevDeg m + semaevDeg m` and `semaevDeg (m + 1) = 2 * semaevDeg m`. -/
theorem semaevDeg_succ_doubling {m : ℕ} (hm : 2 ≤ m) :
    semaevDeg (m + 1) = semaevDeg m + semaevDeg m ∧
    semaevDeg (m + 1) = 2 * semaevDeg m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : 2 + k + 1 = k + 3 := by omega
  have h2 : k + 2 = 2 + k := by omega
  rw [h1]
  constructor
  · simp only [semaevDeg, h2]
  · simp only [semaevDeg, h2]
    ring

/-- **Sylvester Resultant Split-Tree Invariance**:
forming `f_{k + j - 2} = Res_X(f_k(x₁, ..., x_{k-1}, X), f_j(x_k, ..., x_{k+j-2}, X))`
for any `k ≥ 2`, `j ≥ 2` multiplies univariate degrees as
`semaevDeg k * semaevDeg j = semaevDeg (k + j - 2)`. -/
theorem semaev_resultant_split {k j : ℕ} (hk : 2 ≤ k) (hj : 2 ≤ j) :
    semaevDeg k * semaevDeg j = semaevDeg (k + j - 2) := by
  have hkj : 2 ≤ k + j - 2 := by omega
  rw [semaevDeg_eq_pow hk, semaevDeg_eq_pow hj, semaevDeg_eq_pow hkj, ← pow_add]
  congr 1
  omega

/-- Strict monotonicity of Semaev univariate degree for `2 ≤ m₁ < m₂`. -/
theorem semaevDeg_strict_mono {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hlt : m₁ < m₂) :
    semaevDeg m₁ < semaevDeg m₂ := by
  rw [semaevDeg_eq_pow hm₁, semaevDeg_eq_pow (by omega)]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

end CoreDoubling

section BezoutAndMacaulay

/-- Bezout degree bound for an `m`-equation Semaev polynomial system of univariate degree
`semaevDeg m`: `B(m) = (semaevDeg m) ^ m`. -/
def bezoutBound (m : ℕ) : ℕ :=
  (semaevDeg m) ^ m

/-- Macaulay regularity degree bound for an `m`-variable system of `m` Semaev polynomials
of univariate degree `d = semaevDeg m`: `D_Mac(m) = 1 + m * (d - 1)`. -/
def macaulayBound (m : ℕ) : ℕ :=
  1 + m * (semaevDeg m - 1)

/-- Exact closed form of the Bezout product for `m ≥ 2`:
`bezoutBound m = 2 ^ (m * (m - 2))`. -/
theorem bezoutBound_eq_pow {m : ℕ} (hm : 2 ≤ m) :
    bezoutBound m = 2 ^ (m * (m - 2)) := by
  unfold bezoutBound
  rw [semaevDeg_eq_pow hm, ← pow_mul, Nat.mul_comm]

/-- Super-exponential Bezout explosion: for all `m ≥ 3`,
`2 ^ m ≤ bezoutBound m` (and `2 ^ (m * (m - 2))` strictly exceeds `2 ^ m` for `m ≥ 4`). -/
theorem bezoutBound_superexponential {m : ℕ} (hm : 3 ≤ m) :
    2 ^ m ≤ bezoutBound m := by
  rw [bezoutBound_eq_pow (by omega)]
  have hexp : m ≤ m * (m - 2) := by
    have h1 : 1 ≤ m - 2 := by omega
    calc
      m = m * 1 := (Nat.mul_one m).symm
      _ ≤ m * (m - 2) := Nat.mul_le_mul_left m h1
  exact Nat.pow_le_pow_right (by norm_num) hexp

/-- Exact ratio of consecutive Bezout bounds (`m ≥ 2`):
`bezoutBound (m + 1) = bezoutBound m * 2 ^ (2 * m - 1)`. -/
theorem bezoutBound_succ_ratio {m : ℕ} (hm : 2 ≤ m) :
    bezoutBound (m + 1) = bezoutBound m * 2 ^ (2 * m - 1) := by
  rw [bezoutBound_eq_pow (by omega), bezoutBound_eq_pow hm, ← pow_add]
  congr 1
  have hsub : m + 1 - 2 = m - 1 := by omega
  rw [hsub]
  zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ 2 * m by omega]
  ring

/-- Macaulay regularity bound strictly increases across `m ≥ 3`. -/
theorem macaulayBound_strict_mono {m₁ m₂ : ℕ} (hm₁ : 3 ≤ m₁) (hlt : m₁ < m₂) :
    macaulayBound m₁ < macaulayBound m₂ := by
  unfold macaulayBound
  have hd1 : 2 ≤ semaevDeg m₁ := by
    rw [semaevDeg_eq_pow (by omega)]
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m₁ - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hd_lt : semaevDeg m₁ < semaevDeg m₂ := semaevDeg_strict_mono (by omega) hlt
  have hsub_lt : semaevDeg m₁ - 1 < semaevDeg m₂ - 1 := by omega
  have hmul : m₁ * (semaevDeg m₁ - 1) < m₂ * (semaevDeg m₂ - 1) := by
    calc
      m₁ * (semaevDeg m₁ - 1) < m₁ * (semaevDeg m₂ - 1) :=
        Nat.mul_lt_mul_of_pos_left hsub_lt (by omega)
      _ ≤ m₂ * (semaevDeg m₂ - 1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Concrete window certification across `m ∈ [3, 12]`:
`2 ≤ semaevDeg m ≤ 1024`, `8 ≤ bezoutBound m ≤ 2 ^ 120`, and exact boundary values at
`m ∈ {3, 4, 8, 12}`. -/
theorem semaev_window_3_to_12 {m : ℕ} (hlo : 3 ≤ m) (hhi : m ≤ 12) :
    2 ≤ semaevDeg m ∧ semaevDeg m ≤ 1024 ∧
    8 ≤ bezoutBound m ∧ bezoutBound m ≤ 2 ^ 120 := by
  rw [semaevDeg_eq_pow (by omega), bezoutBound_eq_pow (by omega)]
  have hd_lo : 2 ≤ 2 ^ (m - 2) := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hd_hi : 2 ^ (m - 2) ≤ 1024 := by
    calc
      2 ^ (m - 2) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 1024 := by norm_num
  have hb_lo : 8 ≤ 2 ^ (m * (m - 2)) := by
    have hexp : 3 ≤ m * (m - 2) := by
      have h1 : 1 ≤ m - 2 := by omega
      calc
        3 = 3 * 1 := by norm_num
        _ ≤ m * (m - 2) := Nat.mul_le_mul hlo h1
    calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (m * (m - 2)) := Nat.pow_le_pow_right (by norm_num) hexp
  have hb_hi : 2 ^ (m * (m - 2)) ≤ 2 ^ 120 := by
    have hexp : m * (m - 2) ≤ 120 := by
      calc
        m * (m - 2) ≤ 12 * 10 := Nat.mul_le_mul hhi (by omega)
        _ = 120 := by norm_num
    exact Nat.pow_le_pow_right (by norm_num) hexp
  exact ⟨hd_lo, hd_hi, hb_lo, hb_hi⟩

/-- Exact tabulated Semaev degrees and Macaulay bounds at `m = 3, 4, 8, 12`. -/
theorem semaev_anchor_values :
    semaevDeg 3 = 2 ∧ semaevDeg 4 = 4 ∧ semaevDeg 8 = 64 ∧ semaevDeg 12 = 1024 ∧
    macaulayBound 3 = 4 ∧ macaulayBound 4 = 13 ∧ macaulayBound 12 = 12277 := by
  decide

end BezoutAndMacaulay

section SemaevS3Symmetry

/-- Explicit 3rd Semaev summation polynomial `S₃(x₁, x₂, x₃)` for short Weierstrass curve
`y² = x³ + A*x + B` over any commutative ring `R`. -/
def semaevS3 {R : Type*} [CommRing R] (A B x₁ x₂ x₃ : R) : R :=
  (x₁ - x₂) ^ 2 * x₃ ^ 2
    - 2 * ((x₁ + x₂) * (x₁ * x₂ + A) + 2 * B) * x₃
    + (x₁ * x₂ - A) ^ 2 - 4 * B * (x₁ + x₂)

/-- `S₃` is symmetric under swapping `x₁` and `x₂`. -/
theorem semaevS3_swap12 {R : Type*} [CommRing R] (A B x₁ x₂ x₃ : R) :
    semaevS3 A B x₁ x₂ x₃ = semaevS3 A B x₂ x₁ x₃ := by
  unfold semaevS3
  ring

/-- `S₃` is symmetric under swapping `x₂` and `x₃` (hence fully `S₃`-symmetric, confirming
identical univariate degree `2 = 2^(3 - 2)` in each variable). -/
theorem semaevS3_swap23 {R : Type*} [CommRing R] (A B x₁ x₂ x₃ : R) :
    semaevS3 A B x₁ x₂ x₃ = semaevS3 A B x₁ x₃ x₂ := by
  unfold semaevS3
  ring

end SemaevS3Symmetry

end SemaevDegreeDoubling
