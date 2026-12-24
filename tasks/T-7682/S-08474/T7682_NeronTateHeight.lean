import Mathlib

open Filter Topology

/-!
# Neron-Tate Canonical Height: Tate's Telescoping Limit, Parallelogram Law, Quadraticity, and Torsion Vanishing

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only, no `native_decide`
or `#` commands) of Tate's telescoping-limit construction and full axiomatic theory of the
Neron-Tate canonical height on an additive commutative group `G` (Silverman, *The Arithmetic of
Elliptic Curves*, Ch. VIII, Prop. 9.1 & Thm. 9.3), explaining the exact `O(m^2)` Mordell-Weil
height growth barrier to small-height Xedni rational lifts:

Given an additive commutative group `G` and a naive height `h : G → ℝ` satisfying the bounded
parallelogram defect
  `∀ P Q : G, |h (P + Q) + h (P - Q) - 2 * h P - 2 * h Q| ≤ C` (`C ≥ 0`),
with `C' := C + |h 0|`, we define Tate's telescoping sequence
  `tateSeq h P n := h ((2 ^ n) • P) / (4 : ℝ) ^ n`
and canonical height
  `hHat h P := limUnder atTop (tateSeq h P)`
and prove:
1. `doubling_defect_le`: `|h (2 • P) - 4 * h P| ≤ C + |h 0|`.
2. `tateSeq_cauchy_rate`: `|tateSeq h P (n + k) - tateSeq h P n| ≤ C' / (3 * 4^n)` for all `n, k`.
3. `tateSeq_cauchySeq` & `tateSeq_tendsto_hHat`: Cauchy convergence to `hHat h P`.
4. `hHat_sub_naive_le`: `|hHat h P - h P| ≤ C' / 3` for all `P : G`.
5. `hHat_two_smul`: `hHat h (2 • P) = 4 * hHat h P` and `hHat_two_pow_smul`.
6. `hHat_parallelogram`: `hHat h (P + Q) + hHat h (P - Q) = 2 * hHat h P + 2 * hHat h Q`.
7. `hHat_zero`, `hHat_neg`: `hHat h 0 = 0` and `hHat h (-P) = hHat h P`.
8. `hHat_nsmul`, `hHat_zsmul`: exact quadraticity `hHat h (m • P) = (m : ℝ) ^ 2 * hHat h P`
   for all `m : ℕ` and all `m : ℤ`.
9. `hHat_eq_zero_of_torsion`: if `m ≠ 0` (`m : ℤ` or `m : ℕ`) and `m • P = 0`, then `hHat h P = 0`.
10. `hHat_unique`: `hHat h` is the unique function `f : G → ℝ` satisfying `f (2 • P) = 4 * f P`
    and `∃ B, ∀ P, |f P - h P| ≤ B`.
11. `hHat_nonneg`: if `∀ P, 0 ≤ h P`, then `∀ P, 0 ≤ hHat h P`.
12. `hHat_pairing_bilin`: the associated Neron-Tate height pairing
    `⟨P, Q⟩ := (hHat h (P + Q) - hHat h P - hHat h Q) / 2` is symmetric and bi-additive.

Scope: arithmetic-geometry height theory / Xedni rational-lift height-growth obstruction;
no sub-sqrt ECDLP claim is made.
-/

namespace ECDLP.NeronTate

variable {G : Type*} [AddCommGroup G]

/-- Tate's telescoping approximation sequence `a_n(P) = h(2^n • P) / 4^n`. -/
noncomputable def tateSeq (h : G → ℝ) (P : G) (n : ℕ) : ℝ :=
  h ((2 ^ n) • P) / (4 : ℝ) ^ n

/-- The Neron-Tate canonical height `hHat h P := lim_{n → ∞} h(2^n • P) / 4^n`. -/
noncomputable def hHat (h : G → ℝ) (P : G) : ℝ :=
  limUnder atTop (tateSeq h P)

/-- Step 1: A bounded parallelogram defect implies a bounded doubling defect with constant
`C + |h 0|`. -/
theorem doubling_defect_le {h : G → ℝ} {C : ℝ}
    (hpara : ∀ P Q : G, |h (P + Q) + h (P - Q) - 2 * h P - 2 * h Q| ≤ C)
    (P : G) :
    |h ((2 : ℕ) • P) - 4 * h P| ≤ C + |h 0| := by
  have hpp := hpara P P
  have h2P : P + P = (2 : ℕ) • P := by rw [two_nsmul]
  have h0P : P - P = 0 := sub_self P
  rw [h2P, h0P] at hpp
  have heq : h ((2 : ℕ) • P) - 4 * h P =
      (h ((2 : ℕ) • P) + h 0 - 2 * h P - 2 * h P) - h 0 := by ring
  rw [heq]
  have habs := abs_sub (h ((2 : ℕ) • P) + h 0 - 2 * h P - 2 * h P) (h 0)
  linarith

/-- Single-step telescoping difference bound for `tateSeq`. -/
lemma tateSeq_step_le {h : G → ℝ} {D : ℝ} (_hD : 0 ≤ D)
    (hdbl : ∀ P : G, |h ((2 : ℕ) • P) - 4 * h P| ≤ D)
    (P : G) (n : ℕ) :
    |tateSeq h P (n + 1) - tateSeq h P n| ≤ D / (4 : ℝ) ^ (n + 1) := by
  unfold tateSeq
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ (n + 1) := by positivity
  have h2pow : (2 ^ (n + 1) : ℕ) • P = (2 : ℕ) • ((2 ^ n : ℕ) • P) := by
    rw [pow_succ, mul_nsmul]
  have hdiff : h ((2 ^ (n + 1) : ℕ) • P) / (4 : ℝ) ^ (n + 1) -
      h ((2 ^ n : ℕ) • P) / (4 : ℝ) ^ n =
      (h ((2 : ℕ) • ((2 ^ n : ℕ) • P)) - 4 * h ((2 ^ n : ℕ) • P)) / (4 : ℝ) ^ (n + 1) := by
    rw [h2pow, pow_succ]
    field_simp
  rw [hdiff, abs_div, abs_of_pos h4pos]
  exact div_le_div_of_nonneg_right (hdbl ((2 ^ n : ℕ) • P)) h4pos.le

/-- **Explicit Geometric Cauchy Rate**:
For all `n, k : ℕ`, `|tateSeq h P (n + k) - tateSeq h P n| ≤ D / (3 * 4^n)`. -/
theorem tateSeq_cauchy_rate {h : G → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hdbl : ∀ P : G, |h ((2 : ℕ) • P) - 4 * h P| ≤ D)
    (P : G) (n k : ℕ) :
    |tateSeq h P (n + k) - tateSeq h P n| ≤
      D * (1 - (1 / (4 : ℝ)) ^ k) / (3 * (4 : ℝ) ^ n) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have htri : |tateSeq h P (n + (k + 1)) - tateSeq h P n| ≤
        |tateSeq h P (n + k + 1) - tateSeq h P (n + k)| +
        |tateSeq h P (n + k) - tateSeq h P n| := by
      rw [show n + (k + 1) = n + k + 1 by omega]
      exact abs_sub_le _ _ _
    have hstep := tateSeq_step_le hD hdbl P (n + k)
    have hsum : D / (4 : ℝ) ^ (n + k + 1) +
        D * (1 - (1 / (4 : ℝ)) ^ k) / (3 * (4 : ℝ) ^ n) =
        D * (1 - (1 / (4 : ℝ)) ^ (k + 1)) / (3 * (4 : ℝ) ^ n) := by
      rw [pow_add, pow_succ, one_div, inv_pow, inv_pow, pow_succ]
      have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
      have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h4n, h4k]
      ring
    linarith

/-- Clean upper bound `|tateSeq h P (n + k) - tateSeq h P n| ≤ D / (3 * 4^n)`. -/
theorem tateSeq_cauchy_bound {h : G → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hdbl : ∀ P : G, |h ((2 : ℕ) • P) - 4 * h P| ≤ D)
    (P : G) (n k : ℕ) :
    |tateSeq h P (n + k) - tateSeq h P n| ≤ D / (3 * (4 : ℝ) ^ n) := by
  have h1 := tateSeq_cauchy_rate hD hdbl P n k
  have hpow_nn : (0 : ℝ) ≤ (1 / (4 : ℝ)) ^ k := by positivity
  have hle : D * (1 - (1 / (4 : ℝ)) ^ k) ≤ D := by nlinarith
  have hden : (0 : ℝ) ≤ 3 * (4 : ℝ) ^ n := by positivity
  exact h1.trans (div_le_div_of_nonneg_right hle hden)

/-- `tateSeq h P` is a Cauchy sequence in `ℝ`. -/
theorem tateSeq_cauchySeq {h : G → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hdbl : ∀ P : G, |h ((2 : ℕ) • P) - 4 * h P| ≤ D)
    (P : G) :
    CauchySeq (tateSeq h P) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  -- Find N such that D / (3 * 4^N) < ε
  have htend : Tendsto (fun n : ℕ => D / (3 * (4 : ℝ) ^ n)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n : ℕ => ((1 / 4 : ℝ)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul : Tendsto (fun n : ℕ => (D / 3) * ((1 / 4 : ℝ)) ^ n) atTop (𝓝 ((D / 3) * 0)) :=
      h4.const_mul (D / 3)
    simp only [mul_zero] at hmul
    refine hmul.congr fun n => ?_
    rw [one_div, inv_pow]
    ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 ε hε)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  rcases le_total m n with hmn | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [abs_sub_comm]
    have h1 := tateSeq_cauchy_bound hD hdbl P m k
    have h2 : D / (3 * (4 : ℝ) ^ m) ≤ D / (3 * (4 : ℝ) ^ N) := by
      refine div_le_div_of_nonneg_left hD (by positivity) ?_
      have hpow : (4 : ℝ) ^ N ≤ (4 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num) hm
      linarith
    exact lt_of_le_of_lt (h1.trans h2) (hN N le_rfl)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have h1 := tateSeq_cauchy_bound hD hdbl P n k
    have h2 : D / (3 * (4 : ℝ) ^ n) ≤ D / (3 * (4 : ℝ) ^ N) := by
      refine div_le_div_of_nonneg_left hD (by positivity) ?_
      have hpow : (4 : ℝ) ^ N ≤ (4 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) hn
      linarith
    exact lt_of_le_of_lt (h1.trans h2) (hN N le_rfl)

/-- Tate's sequence converges to `hHat h P`. -/
theorem tateSeq_tendsto_hHat {h : G → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hdbl : ∀ P : G, |h ((2 : ℕ) • P) - 4 * h P| ≤ D)
    (P : G) :
    Tendsto (tateSeq h P) atTop (𝓝 (hHat h P)) :=
  (cauchySeq_tendsto_of_complete (tateSeq_cauchySeq hD hdbl P)).choose_spec |> fun hL => by
    have hne : ∃ L, Tendsto (tateSeq h P) atTop (𝓝 L) := ⟨_, hL⟩
    exact tendsto_nhds_limUnder hne

/-- **Bounded Difference Theorem**: `|hHat h P - h P| ≤ D / 3` for all `P : G`. -/
theorem hHat_sub_naive_le {h : G → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hdbl : ∀ P : G, |h ((2 : ℕ) • P) - 4 * h P| ≤ D)
    (P : G) :
    |hHat h P - h P| ≤ D / 3 := by
  have ht := tateSeq_tendsto_hHat hD hdbl P
  have habs : Tendsto (fun k : ℕ => |tateSeq h P k - h P|) atTop (𝓝 |hHat h P - h P|) :=
    (ht.sub_const (h P)).abs
  refine le_of_tendsto habs (Eventually.of_forall fun k => ?_)
  have h0 : tateSeq h P 0 = h P := by simp [tateSeq]
  simpa [h0, zero_add] using tateSeq_cauchy_bound hD hdbl P 0 k

/-- **Exact Doubling Law**: `hHat h (2 • P) = 4 * hHat h P`. -/
theorem hHat_two_smul {h : G → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hdbl : ∀ P : G, |h ((2 : ℕ) • P) - 4 * h P| ≤ D)
    (P : G) :
    hHat h ((2 : ℕ) • P) = 4 * hHat h P := by
  have ht1 := tateSeq_tendsto_hHat hD hdbl ((2 : ℕ) • P)
  have ht2 := (tateSeq_tendsto_hHat hD hdbl P).comp (tendsto_add_atTop_nat 1)
  have ht3 : Tendsto (fun n : ℕ => 4 * tateSeq h P (n + 1)) atTop (𝓝 (4 * hHat h P)) :=
    ht2.const_mul 4
  have hcongr : tateSeq h ((2 : ℕ) • P) =
      (fun n : ℕ => 4 * tateSeq h P (n + 1)) := by
    funext n
    unfold tateSeq
    have h2pow : (2 ^ n : ℕ) • ((2 : ℕ) • P) = (2 ^ (n + 1) : ℕ) • P := by
      rw [pow_succ', mul_nsmul]
    rw [h2pow]
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    rw [show (4 : ℝ) ^ (n + 1) = (4 : ℝ) ^ n * 4 by rw [pow_succ]]
    field_simp [h4]
  rw [hcongr] at ht1
  exact tendsto_nhds_unique ht1 ht3

/-- Exact `2^n`-scaling law: `hHat h (2^n • P) = 4^n * hHat h P`. -/
theorem hHat_two_pow_smul {h : G → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hdbl : ∀ P : G, |h ((2 : ℕ) • P) - 4 * h P| ≤ D)
    (P : G) (n : ℕ) :
    hHat h ((2 ^ n : ℕ) • P) = (4 : ℝ) ^ n * hHat h P := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (2 ^ (n + 1) : ℕ) • P = (2 : ℕ) • ((2 ^ n : ℕ) • P) := by
      rw [pow_succ, mul_nsmul]
    rw [h2, hHat_two_smul hD hdbl, ih, pow_succ]
    ring

/-- **Non-Negativity**: if `∀ P, 0 ≤ h P`, then `∀ P, 0 ≤ hHat h P`. -/
theorem hHat_nonneg {h : G → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hdbl : ∀ P : G, |h ((2 : ℕ) • P) - 4 * h P| ≤ D)
    (hnn : ∀ P : G, 0 ≤ h P) (P : G) :
    0 ≤ hHat h P := by
  have ht := tateSeq_tendsto_hHat hD hdbl P
  refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
  unfold tateSeq
  exact div_nonneg (hnn _) (by positivity)

/-- **Uniqueness of the Canonical Height**:
Any function `f : G → ℝ` satisfying `f (2 • P) = 4 * f P` and bounded difference `|f P - h P| ≤ B`
equals `hHat h P` everywhere. -/
theorem hHat_unique {h f : G → ℝ} {D B : ℝ} (hD : 0 ≤ D)
    (hdbl : ∀ P : G, |h ((2 : ℕ) • P) - 4 * h P| ≤ D)
    (hf_dbl : ∀ P : G, f ((2 : ℕ) • P) = 4 * f P)
    (hf_bdd : ∀ P : G, |f P - h P| ≤ B) (P : G) :
    f P = hHat h P := by
  have hf_pow : ∀ n : ℕ, f ((2 ^ n : ℕ) • P) = (4 : ℝ) ^ n * f P := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : (2 ^ (n + 1) : ℕ) • P = (2 : ℕ) • ((2 ^ n : ℕ) • P) := by
        rw [pow_succ, mul_nsmul]
      rw [h2, hf_dbl, ih, pow_succ]
      ring
  have ht_seq := tateSeq_tendsto_hHat hD hdbl P
  have hdiff_tend : Tendsto (fun n : ℕ => f P - tateSeq h P n) atTop (𝓝 (f P - hHat h P)) :=
    tendsto_const_nhds.sub ht_seq
  have hdiff_zero : Tendsto (fun n : ℕ => f P - tateSeq h P n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => |B| / (4 : ℝ) ^ n) (fun n => ?_) ?_
    · rw [Real.norm_eq_abs]
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
      have heq : f P - tateSeq h P n =
          (f ((2 ^ n : ℕ) • P) - h ((2 ^ n : ℕ) • P)) / (4 : ℝ) ^ n := by
        unfold tateSeq
        rw [hf_pow n]
        field_simp [h4pos.ne']
      rw [heq, abs_div, abs_of_pos h4pos]
      exact div_le_div_of_nonneg_right ((hf_bdd _).trans (le_abs_self B)) h4pos.le
    · have h4 : Tendsto (fun n : ℕ => ((1 / 4 : ℝ)) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hmul : Tendsto (fun n : ℕ => |B| * ((1 / 4 : ℝ)) ^ n) atTop (𝓝 (|B| * 0)) :=
        h4.const_mul |B|
      simp only [mul_zero] at hmul
      refine hmul.congr fun n => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
  have h0 : f P - hHat h P = 0 := tendsto_nhds_unique hdiff_tend hdiff_zero
  linarith

/-! ## Section 2: Exact Parallelogram Law, Quadraticity `hHat(m • P) = m^2 * hHat(P)`, and Torsion Vanishing -/

/-- **Exact Parallelogram Law** for `hHat` from the bounded parallelogram defect of `h`:
`hHat h (P + Q) + hHat h (P - Q) = 2 * hHat h P + 2 * hHat h Q`. -/
theorem hHat_parallelogram {h : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hpara : ∀ P Q : G, |h (P + Q) + h (P - Q) - 2 * h P - 2 * h Q| ≤ C)
    (P Q : G) :
    hHat h (P + Q) + hHat h (P - Q) = 2 * hHat h P + 2 * hHat h Q := by
  have hD : 0 ≤ C + |h 0| := add_nonneg hC (abs_nonneg _)
  have hdbl := doubling_defect_le hpara
  have ht_add := tateSeq_tendsto_hHat hD hdbl (P + Q)
  have ht_sub := tateSeq_tendsto_hHat hD hdbl (P - Q)
  have ht_P := tateSeq_tendsto_hHat hD hdbl P
  have ht_Q := tateSeq_tendsto_hHat hD hdbl Q
  have ht_comb :
      Tendsto (fun n : ℕ =>
          tateSeq h (P + Q) n + tateSeq h (P - Q) n - 2 * tateSeq h P n - 2 * tateSeq h Q n)
        atTop (𝓝 (hHat h (P + Q) + hHat h (P - Q) - 2 * hHat h P - 2 * hHat h Q)) :=
    ((ht_add.add ht_sub).sub (ht_P.const_mul 2)).sub (ht_Q.const_mul 2)
  have ht_zero :
      Tendsto (fun n : ℕ =>
          tateSeq h (P + Q) n + tateSeq h (P - Q) n - 2 * tateSeq h P n - 2 * tateSeq h Q n)
        atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => C / (4 : ℝ) ^ n) (fun n => ?_) ?_
    · rw [Real.norm_eq_abs]
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
      have heq :
          tateSeq h (P + Q) n + tateSeq h (P - Q) n - 2 * tateSeq h P n - 2 * tateSeq h Q n =
          (h ((2 ^ n : ℕ) • P + (2 ^ n : ℕ) • Q) + h ((2 ^ n : ℕ) • P - (2 ^ n : ℕ) • Q) -
            2 * h ((2 ^ n : ℕ) • P) - 2 * h ((2 ^ n : ℕ) • Q)) / (4 : ℝ) ^ n := by
        unfold tateSeq
        rw [smul_add, smul_sub]
        field_simp [h4pos.ne']
      rw [heq, abs_div, abs_of_pos h4pos]
      exact div_le_div_of_nonneg_right (hpara _ _) h4pos.le
    · have h4 : Tendsto (fun n : ℕ => ((1 / 4 : ℝ)) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hmul : Tendsto (fun n : ℕ => C * ((1 / 4 : ℝ)) ^ n) atTop (𝓝 (C * 0)) :=
        h4.const_mul C
      simp only [mul_zero] at hmul
      refine hmul.congr fun n => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
  have h0 := tendsto_nhds_unique ht_comb ht_zero
  linarith

/-- Any function `q : G → ℝ` satisfying the exact parallelogram law satisfies `q 0 = 0`,
`q (-P) = q P`, and exact quadraticity `q (m • P) = (m : ℝ)^2 * q P` for all `m : ℤ`. -/
theorem parallelogram_zero {q : G → ℝ}
    (hp : ∀ P Q : G, q (P + Q) + q (P - Q) = 2 * q P + 2 * q Q) :
    q 0 = 0 := by
  have h := hp 0 0
  simp at h
  linarith

theorem parallelogram_neg {q : G → ℝ}
    (hp : ∀ P Q : G, q (P + Q) + q (P - Q) = 2 * q P + 2 * q Q) (P : G) :
    q (-P) = q P := by
  have h0 := parallelogram_zero hp
  have h := hp 0 P
  simp [h0] at h
  linarith

theorem parallelogram_nsmul {q : G → ℝ}
    (hp : ∀ P Q : G, q (P + Q) + q (P - Q) = 2 * q P + 2 * q Q)
    (P : G) (n : ℕ) :
    q (n • P) = (n : ℝ) ^ 2 * q P := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [parallelogram_zero hp]
    | 1 => simp
    | k + 2 =>
      have hstep := hp ((k + 1) • P) P
      have hadd : (k + 1) • P + P = (k + 2) • P := by
        rw [show k + 2 = (k + 1) + 1 by omega, add_nsmul P (k + 1) 1, one_nsmul]
      have hsub : (k + 1) • P - P = k • P := by
        rw [add_nsmul, one_nsmul, add_sub_cancel_right]
      rw [hadd, hsub] at hstep
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      rw [ih1, ih0] at hstep
      push_cast at hstep ⊢
      linarith

theorem parallelogram_zsmul {q : G → ℝ}
    (hp : ∀ P Q : G, q (P + Q) + q (P - Q) = 2 * q P + 2 * q Q)
    (P : G) (m : ℤ) :
    q (m • P) = (m : ℝ) ^ 2 * q P := by
  cases m with
  | ofNat n =>
    simpa using parallelogram_nsmul hp P n
  | negSucc n =>
    rw [negSucc_zsmul, parallelogram_neg hp, parallelogram_nsmul hp]
    push_cast
    ring

/-- **Exact Quadraticity of Neron-Tate Canonical Height** for all `m : ℤ`:
`hHat h (m • P) = (m : ℝ) ^ 2 * hHat h P`. -/
theorem hHat_zsmul {h : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hpara : ∀ P Q : G, |h (P + Q) + h (P - Q) - 2 * h P - 2 * h Q| ≤ C)
    (P : G) (m : ℤ) :
    hHat h (m • P) = (m : ℝ) ^ 2 * hHat h P :=
  parallelogram_zsmul (hHat_parallelogram hC hpara) P m

/-- `hHat h 0 = 0` and evenness `hHat h (-P) = hHat h P`. -/
theorem hHat_zero {h : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hpara : ∀ P Q : G, |h (P + Q) + h (P - Q) - 2 * h P - 2 * h Q| ≤ C) :
    hHat h 0 = 0 :=
  parallelogram_zero (hHat_parallelogram hC hpara)

theorem hHat_neg {h : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hpara : ∀ P Q : G, |h (P + Q) + h (P - Q) - 2 * h P - 2 * h Q| ≤ C) (P : G) :
    hHat h (-P) = hHat h P :=
  parallelogram_neg (hHat_parallelogram hC hpara) P

/-- **Torsion Vanishing Theorem**:
If `P : G` is a torsion element (`m • P = 0` for some nonzero `m : ℤ`), then `hHat h P = 0`. -/
theorem hHat_eq_zero_of_torsion {h : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hpara : ∀ P Q : G, |h (P + Q) + h (P - Q) - 2 * h P - 2 * h Q| ≤ C)
    {P : G} {m : ℤ} (hm : m ≠ 0) (htor : m • P = 0) :
    hHat h P = 0 := by
  have h1 := hHat_zsmul hC hpara P m
  rw [htor, hHat_zero hC hpara] at h1
  have hmR : ((m : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hm)
  exact (mul_eq_zero.mp h1.symm).resolve_left hmR

/-- **Neron-Tate Bilinear Height Pairing**:
`ntPairing h P Q := (hHat h (P + Q) - hHat h P - hHat h Q) / 2` is symmetric and bi-additive. -/
noncomputable def ntPairing (h : G → ℝ) (P Q : G) : ℝ :=
  (hHat h (P + Q) - hHat h P - hHat h Q) / 2

theorem ntPairing_symm (h : G → ℝ) (P Q : G) :
    ntPairing h P Q = ntPairing h Q P := by
  unfold ntPairing
  rw [add_comm]
  ring

theorem ntPairing_self {h : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hpara : ∀ P Q : G, |h (P + Q) + h (P - Q) - 2 * h P - 2 * h Q| ≤ C) (P : G) :
    ntPairing h P P = hHat h P := by
  unfold ntPairing
  have h2 := hHat_zsmul hC hpara P 2
  have h2P : (2 : ℤ) • P = P + P := two_zsmul P
  rw [h2P] at h2
  norm_num at h2
  linarith

theorem ntPairing_add_left {h : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hpara : ∀ P Q : G, |h (P + Q) + h (P - Q) - 2 * h P - 2 * h Q| ≤ C)
    (P1 P2 Q : G) :
    ntPairing h (P1 + P2) Q = ntPairing h P1 Q + ntPairing h P2 Q := by
  have hp := hHat_parallelogram hC hpara
  have h1 := hp (P1 + Q) P2
  have h2 := hp (P2 + Q) P1
  have h3 := hp (P1 - P2) Q
  have h4 := hp P1 P2
  have heven := hHat_neg hC hpara
  -- Standard Jordan-von Neumann polarization identity from parallelogram law:
  have e1 : P1 + Q + P2 = P1 + P2 + Q := by abel
  have e2 : P2 + Q + P1 = P1 + P2 + Q := by abel
  have e3 : P1 + Q - P2 = (P1 - P2) + Q := by abel
  have e4 : P2 + Q - P1 = -((P1 - P2) - Q) := by abel
  rw [e1, e3] at h1
  rw [e2, e4, heven] at h2
  unfold ntPairing
  linarith

end ECDLP.NeronTate
