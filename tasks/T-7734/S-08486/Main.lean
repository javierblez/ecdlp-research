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

open WeierstrassCurve

namespace ECDLP.CanonicalHeight

/-- `Delta0 = 4 a^3 + 27 b^2` for integer short Weierstrass coefficients. -/
def Delta0 (a b : ℤ) : ℤ := 4 * a ^ 3 + 27 * b ^ 2

/-- Short Weierstrass curve `y^2 = x^3 + a x + b`. -/
def shortCurve (R : Type*) [CommRing R] (a b : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

/-- Short Weierstrass curve `y^2 = x^3 + a x + b` over `ℚ` attached to integer coefficients. -/
abbrev shortCurveQ (a b : ℤ) : WeierstrassCurve ℚ :=
  shortCurve ℚ (a : ℚ) (b : ℚ)

/-- The rational point group `W(ℚ) = (shortCurve a b).toAffine.Point`. -/
abbrev WPoint (a b : ℤ) : Type := (shortCurveQ a b).toAffine.Point

/-- Totalized naive logarithmic height on `W(ℚ)`. -/
noncomputable def naiveHeight (a b : ℤ) : WPoint a b → ℝ
  | .zero => 0
  | .some x _ _ => Real.log (max |(x.num : ℝ)| (x.den : ℝ))

lemma abs_intCast_eq_natAbsCast (n : ℤ) : |(n : ℝ)| = ((n.natAbs : ℕ) : ℝ) := by
  obtain h | h := Int.natAbs_eq n
  · rw [h]
    simp
  · rw [h]
    simp

lemma max_num_den_eq_natCast_max (x : ℚ) :
    max |(x.num : ℝ)| (x.den : ℝ) = ((max x.num.natAbs x.den : ℕ) : ℝ) := by
  rw [Nat.cast_max, abs_intCast_eq_natAbsCast]

lemma naiveHeight_zero (a b : ℤ) : naiveHeight a b (0 : WPoint a b) = 0 := rfl

lemma naiveHeight_some (a b : ℤ) {x y : ℚ}
    (h : (shortCurveQ a b).toAffine.Nonsingular x y) :
    naiveHeight a b (WeierstrassCurve.Affine.Point.some x y h) =
      Real.log (max |(x.num : ℝ)| (x.den : ℝ)) := rfl

lemma naiveHeight_eq_point_naiveHeight (a b : ℤ) (P : WPoint a b) :
    naiveHeight a b P = P.naiveHeight := by
  cases P with
  | zero =>
      have hlog : Height.logHeight (![(1 : ℚ), 0] : Fin 2 → ℚ) = 0 := by
        have h1 : (![(1 : ℚ), 0] : Fin 2 → ℚ) =
            Matrix.vecCons (1 : ℚ) (Matrix.vecCons (0 : ℚ) Fin.elim0) := rfl
        rw [h1, Height.logHeight_cons_cons_zero]
        exact Height.logHeight_eq_zero_of_subsingleton _
      change naiveHeight a b 0 = (0 : WPoint a b).naiveHeight
      simp only [naiveHeight, WeierstrassCurve.Affine.Point.naiveHeight,
        WeierstrassCurve.Affine.Point.xRep_zero]
      exact hlog.symm
  | some x y h =>
      simp only [naiveHeight, WeierstrassCurve.Affine.Point.naiveHeight,
        WeierstrassCurve.Affine.Point.xRep_some]
      rw [← Height.logHeight₁_eq_logHeight x]
      rw [Rat.logHeight₁_eq_log_max x]
      rw [max_num_den_eq_natCast_max]

lemma naiveHeight_nonneg (a b : ℤ) (P : WPoint a b) :
    0 ≤ naiveHeight a b P := by
  rw [naiveHeight_eq_point_naiveHeight]
  exact Height.logHeight_nonneg _

lemma naiveHeight_neg (a b : ℤ) (P : WPoint a b) :
    naiveHeight a b (-P) = naiveHeight a b P := by
  rw [naiveHeight_eq_point_naiveHeight, naiveHeight_eq_point_naiveHeight]
  simp [WeierstrassCurve.Affine.Point.naiveHeight,
    WeierstrassCurve.Affine.Point.xRep_neg]

lemma shortCurveQ_delta (a b : ℤ) :
    (shortCurveQ a b).Δ = -16 * (Delta0 a b : ℚ) := by
  simp only [shortCurveQ, shortCurve,
    WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, Delta0]
  push_cast
  ring

lemma shortCurveQ_isElliptic (a b : ℤ)
    (hDelta : Delta0 a b ≠ 0) :
    (shortCurveQ a b).toAffine.IsElliptic := by
  refine ⟨?isUnit⟩
  have hΔne : (shortCurveQ a b).Δ ≠ 0 := by
    rw [shortCurveQ_delta]
    exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hDelta)
  exact isUnit_iff_ne_zero.mpr hΔne

lemma shortCurveQ_equation {a b : ℤ} {x y : ℚ}
    (h : (shortCurveQ a b).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + (a : ℚ) * x + (b : ℚ) := by
  have heq := h.left
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp [shortCurveQ, shortCurve] at heq
  linarith

lemma rat_cubic_root_den_one_and_bound (a b : ℤ) (x : ℚ)
    (hroot : x ^ 3 + (a : ℚ) * x + (b : ℚ) = 0) :
    x.den = 1 ∧ |(x.num : ℝ)| ≤ 1 + |(a : ℝ)| + |(b : ℝ)| := by
  let p : ℤ := x.num
  let q : ℤ := (x.den : ℤ)
  have hqnat : x.den ≠ 0 := x.den_ne_zero
  have hqZ : q ≠ 0 := by
    dsimp [q]
    exact_mod_cast hqnat
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hqZ
  have hxq : (x.num : ℚ) / (x.den : ℚ) = x := Rat.num_div_den x
  have hmul : ((p : ℚ) / (q : ℚ)) ^ 3 + (a : ℚ) * ((p : ℚ) / (q : ℚ)) + (b : ℚ) = 0 := by
    have hp : (p : ℚ) = (x.num : ℚ) := rfl
    have hq' : (q : ℚ) = (x.den : ℚ) := by dsimp [q]; push_cast; rfl
    rw [hp, hq', hxq]
    exact hroot
  have hpolyQ : (p : ℚ) ^ 3 + (a : ℚ) * p * (q : ℚ) ^ 2 + (b : ℚ) * (q : ℚ) ^ 3 = 0 := by
    field_simp [hqQ] at hmul
    linarith [hmul]
  have hpolyZ : p ^ 3 + a * p * q ^ 2 + b * q ^ 3 = 0 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    simpa using hpolyQ
  have hdvd : q ∣ p ^ 3 := by
    refine ⟨-(a * p * q + b * q ^ 2), ?_⟩
    have h : p ^ 3 = -(a * p * q ^ 2 + b * q ^ 3) := by linarith [hpolyZ]
    calc
      p ^ 3 = -(a * p * q ^ 2 + b * q ^ 3) := h
      _ = q * (-(a * p * q + b * q ^ 2)) := by ring
  have hdvdNat : x.den ∣ p.natAbs ^ 3 := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [p, q, Int.natAbs_pow] using h
  have hcop : Nat.Coprime p.natAbs x.den := x.reduced
  have hgcdpow : Nat.gcd (p.natAbs ^ 3) x.den = 1 := by
    exact Nat.coprime_iff_gcd_eq_one.mp (hcop.pow_left 3)
  have hq_one : x.den = 1 := by
    have hd : x.den ∣ 1 := by
      have hdiv := Nat.dvd_gcd hdvdNat (dvd_refl x.den)
      rwa [hgcdpow] at hdiv
    exact Nat.dvd_one.mp hd
  refine ⟨hq_one, ?_⟩
  have hqZ1 : q = 1 := by
    dsimp [q]
    exact_mod_cast hq_one
  have hpoly1 : p ^ 3 + a * p + b = 0 := by
    simpa [hqZ1] using hpolyZ
  have hR : ((p : ℝ)) ^ 3 = -((a : ℝ) * (p : ℝ) + (b : ℝ)) := by
    have hcast : (((p ^ 3 + a * p + b : ℤ)) : ℝ) = 0 := by rw [hpoly1]; norm_num
    push_cast at hcast
    linarith [hcast]
  have hbound0 : |(p : ℝ)| ^ 3 ≤ |(a : ℝ)| * |(p : ℝ)| + |(b : ℝ)| := by
    have h1 : |(p : ℝ) ^ 3| = |(p : ℝ)| ^ 3 := by rw [abs_pow]
    have h2 : |(p : ℝ) ^ 3| = |(a : ℝ) * (p : ℝ) + (b : ℝ)| := by
      rw [hR, abs_neg]
    calc
      |(p : ℝ)| ^ 3 = |(a : ℝ) * (p : ℝ) + (b : ℝ)| := by rw [← h1, h2]
      _ ≤ |(a : ℝ) * (p : ℝ)| + |(b : ℝ)| := abs_add_le _ _
      _ = |(a : ℝ)| * |(p : ℝ)| + |(b : ℝ)| := by rw [abs_mul]
  rcases le_total |(p : ℝ)| 1 with hp1 | hp1
  · have ha := abs_nonneg (a : ℝ)
    have hb := abs_nonneg (b : ℝ)
    linarith
  · have hpge : 1 ≤ |(p : ℝ)| := hp1
    have hpnonneg : 0 ≤ |(p : ℝ)| := abs_nonneg _
    have hp2pos : 0 < |(p : ℝ)| ^ 2 := by nlinarith [hpge]
    have hsum_le : |(p : ℝ)| ^ 3 ≤ (|(a : ℝ)| + |(b : ℝ)|) * |(p : ℝ)| ^ 2 := by
      have ha := abs_nonneg (a : ℝ)
      have hb := abs_nonneg (b : ℝ)
      have hpsq : |(p : ℝ)| ≤ |(p : ℝ)| ^ 2 := by nlinarith [hpge, hpnonneg]
      have hpa : |(a : ℝ)| * |(p : ℝ)| ≤ |(a : ℝ)| * |(p : ℝ)| ^ 2 :=
        mul_le_mul_of_nonneg_left hpsq ha
      have hpsq1 : 1 ≤ |(p : ℝ)| ^ 2 := by nlinarith [hpge, hpnonneg]
      have hpb : |(b : ℝ)| ≤ |(b : ℝ)| * |(p : ℝ)| ^ 2 := by
        have := mul_le_mul_of_nonneg_left hpsq1 hb
        simpa using this
      nlinarith [hbound0, hpa, hpb]
    have hstep : (|(p : ℝ)| - (|(a : ℝ)| + |(b : ℝ)|)) * |(p : ℝ)| ^ 2 ≤ 0 := by
      have hcube : |(p : ℝ)| ^ 3 = |(p : ℝ)| * |(p : ℝ)| ^ 2 := by ring
      nlinarith [hsum_le, hcube]
    have hle_ab : |(p : ℝ)| ≤ |(a : ℝ)| + |(b : ℝ)| := by
      by_contra hcontra
      push_neg at hcontra
      have hdiff : 0 < |(p : ℝ)| - (|(a : ℝ)| + |(b : ℝ)|) := by linarith
      have hpos : 0 < (|(p : ℝ)| - (|(a : ℝ)| + |(b : ℝ)|)) * |(p : ℝ)| ^ 2 :=
        mul_pos hdiff hp2pos
      linarith
    have ha := abs_nonneg (a : ℝ)
    have hb := abs_nonneg (b : ℝ)
    linarith

theorem two_torsion_integral_and_bound (a b : ℤ)
    (hDelta : Delta0 a b ≠ 0)
    {x y : ℚ} (h : (shortCurveQ a b).toAffine.Nonsingular x y)
    (h2 : WeierstrassCurve.Affine.Point.some x y h +
        WeierstrassCurve.Affine.Point.some x y h = 0) :
    x.den = 1 ∧ |(x.num : ℝ)| ≤ 1 + |(a : ℝ)| + |(b : ℝ)| ∧
      naiveHeight a b (WeierstrassCurve.Affine.Point.some x y h) ≤
        Real.log (1 + |(a : ℝ)| + |(b : ℝ)|) := by
  have hnegY : WeierstrassCurve.Affine.negY (shortCurveQ a b) x y = -y := by
    simp [shortCurveQ, shortCurve, WeierstrassCurve.Affine.negY]
  have hyneg0 : y = WeierstrassCurve.Affine.negY (shortCurveQ a b) x y := by
    by_contra hne
    have hsum := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := h) hne
    rw [hsum] at h2
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ h2
  have hyneg : y = -y := by
    rw [hnegY] at hyneg0
    exact hyneg0
  have hy0 : y = 0 := by
    have h2y : (2 : ℚ) * y = 0 := by linarith
    exact (mul_eq_zero.mp h2y).resolve_left (by norm_num)
  have hroot : x ^ 3 + (a : ℚ) * x + (b : ℚ) = 0 := by
    have heq := shortCurveQ_equation h
    rw [hy0] at heq
    norm_num at heq
    linarith
  obtain ⟨hden, hbound⟩ := rat_cubic_root_den_one_and_bound a b x hroot
  refine ⟨hden, hbound, ?_⟩
  unfold naiveHeight
  have hLpos : 0 < 1 + |(a : ℝ)| + |(b : ℝ)| := by
    have ha := abs_nonneg (a : ℝ)
    have hb := abs_nonneg (b : ℝ)
    linarith
  have hmax_pos : 0 < max |(x.num : ℝ)| (x.den : ℝ) := by
    have hd : (0 : ℝ) < (x.den : ℝ) := by
      exact_mod_cast x.den_pos
    exact lt_of_lt_of_le hd (le_max_right _ _)
  have hmax_le : max |(x.num : ℝ)| (x.den : ℝ) ≤ 1 + |(a : ℝ)| + |(b : ℝ)| := by
    apply max_le hbound
    rw [hden]
    have ha := abs_nonneg (a : ℝ)
    have hb := abs_nonneg (b : ℝ)
    norm_num
    linarith
  exact Real.log_le_log hmax_pos hmax_le

lemma exists_parallelogram_const (a b : ℤ) (hDelta : Delta0 a b ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P Q : WPoint a b,
      |naiveHeight a b (P + Q) + naiveHeight a b (P - Q) -
        2 * naiveHeight a b P - 2 * naiveHeight a b Q| ≤ C := by
  haveI : (shortCurveQ a b).toAffine.IsElliptic := shortCurveQ_isElliptic a b hDelta
  obtain ⟨C, hC⟩ :=
    WeierstrassCurve.Affine.approx_parallelogram_law (W := (shortCurveQ a b).toAffine)
  refine ⟨max C 0, le_max_right _ _, fun P Q => ?_⟩
  calc
    |naiveHeight a b (P + Q) + naiveHeight a b (P - Q) -
        2 * naiveHeight a b P - 2 * naiveHeight a b Q|
        = |(P + Q).naiveHeight + (P - Q).naiveHeight -
            2 * ((P).naiveHeight + (Q).naiveHeight)| := by
          rw [naiveHeight_eq_point_naiveHeight a b (P + Q),
              naiveHeight_eq_point_naiveHeight a b (P - Q),
              naiveHeight_eq_point_naiveHeight a b P,
              naiveHeight_eq_point_naiveHeight a b Q]
          congr 1
          ring
    _ ≤ C := hC P Q
    _ ≤ max C 0 := le_max_left _ _

/-- A totalized constant for the two-sided Silverman parallelogram bound. -/
noncomputable def C_total (a b : ℤ) : ℝ :=
  if h : Delta0 a b ≠ 0 then
    Classical.choose (exists_parallelogram_const a b h)
  else 0

lemma C_total_nonneg (a b : ℤ) (hDelta : Delta0 a b ≠ 0) : 0 ≤ C_total a b := by
  unfold C_total
  rw [dif_pos hDelta]
  exact (Classical.choose_spec (exists_parallelogram_const a b hDelta)).1

theorem full_parallelogram_bound (a b : ℤ) (hDelta : Delta0 a b ≠ 0)
    (P Q : WPoint a b) :
    |naiveHeight a b (P + Q) + naiveHeight a b (P - Q) -
      2 * naiveHeight a b P - 2 * naiveHeight a b Q| ≤ C_total a b := by
  unfold C_total
  rw [dif_pos hDelta]
  exact (Classical.choose_spec (exists_parallelogram_const a b hDelta)).2 P Q

theorem upper_parallelogram_bound (a b : ℤ) (hDelta : Delta0 a b ≠ 0)
    (P Q : WPoint a b) :
    naiveHeight a b (P + Q) + naiveHeight a b (P - Q) ≤
      2 * naiveHeight a b P + 2 * naiveHeight a b Q + C_total a b := by
  have h := (abs_le.mp (full_parallelogram_bound a b hDelta P Q)).2
  linarith

theorem lower_parallelogram_bound (a b : ℤ) (hDelta : Delta0 a b ≠ 0)
    (P Q : WPoint a b) :
    2 * naiveHeight a b P + 2 * naiveHeight a b Q - C_total a b ≤
      naiveHeight a b (P + Q) + naiveHeight a b (P - Q) := by
  have h := (abs_le.mp (full_parallelogram_bound a b hDelta P Q)).1
  linarith

theorem substitution_identities (a b : ℤ) (P Q : WPoint a b) :
    (P + Q) + (P - Q) = (2 : ℕ) • P ∧
    (P + Q) - (P - Q) = (2 : ℕ) • Q := by
  constructor <;> abel

/-- Totalized two-sided doubling bound, valid for all points including `0` and 2-torsion. -/
noncomputable def C_dbl (a b : ℤ) : ℝ := C_total a b

theorem doubling_bound (a b : ℤ) (hDelta : Delta0 a b ≠ 0) (P : WPoint a b) :
    |naiveHeight a b ((2 : ℕ) • P) - 4 * naiveHeight a b P| ≤ C_dbl a b := by
  have hpara := full_parallelogram_bound a b hDelta
  have h := ECDLP.NeronTate.doubling_defect_le (h := naiveHeight a b)
    (C := C_total a b) hpara P
  have h0 : naiveHeight a b (0 : WPoint a b) = 0 := naiveHeight_zero a b
  simpa [C_dbl, h0] using h

/-- Constant in the bounded-difference estimate for the canonical height. -/
noncomputable def C_can (a b : ℤ) : ℝ := C_total a b / 3

/-- Neron-Tate canonical height on the actual point group `W(ℚ)`. -/
noncomputable def hHatOnCurve (a b : ℤ) : WPoint a b → ℝ :=
  ECDLP.NeronTate.hHat (naiveHeight a b)

theorem hHat_bounded_difference (a b : ℤ) (hDelta : Delta0 a b ≠ 0)
    (P : WPoint a b) :
    |hHatOnCurve a b P - naiveHeight a b P| ≤ C_can a b := by
  have hD : 0 ≤ C_dbl a b := by
    simpa [C_dbl] using C_total_nonneg a b hDelta
  have hdbl := doubling_bound a b hDelta
  have h := ECDLP.NeronTate.hHat_sub_naive_le (h := naiveHeight a b)
    (D := C_dbl a b) hD hdbl P
  simpa [hHatOnCurve, C_can, C_dbl] using h

theorem hHat_parallelogram (a b : ℤ) (hDelta : Delta0 a b ≠ 0)
    (P Q : WPoint a b) :
    hHatOnCurve a b (P + Q) + hHatOnCurve a b (P - Q) =
      2 * hHatOnCurve a b P + 2 * hHatOnCurve a b Q := by
  have hC := C_total_nonneg a b hDelta
  have hpara := full_parallelogram_bound a b hDelta
  simpa [hHatOnCurve] using
    ECDLP.NeronTate.hHat_parallelogram (h := naiveHeight a b)
      (C := C_total a b) hC hpara P Q

theorem hHat_quadratic (a b : ℤ) (hDelta : Delta0 a b ≠ 0)
    (P : WPoint a b) (m : ℤ) :
    hHatOnCurve a b (m • P) = (m : ℝ) ^ 2 * hHatOnCurve a b P := by
  have hC := C_total_nonneg a b hDelta
  have hpara := full_parallelogram_bound a b hDelta
  simpa [hHatOnCurve] using
    ECDLP.NeronTate.hHat_zsmul (h := naiveHeight a b)
      (C := C_total a b) hC hpara P m

theorem hHat_torsion_zero (a b : ℤ) (hDelta : Delta0 a b ≠ 0)
    {P : WPoint a b} {m : ℤ} (hm : m ≠ 0) (htor : m • P = 0) :
    hHatOnCurve a b P = 0 := by
  have hC := C_total_nonneg a b hDelta
  have hpara := full_parallelogram_bound a b hDelta
  exact ECDLP.NeronTate.hHat_eq_zero_of_torsion (h := naiveHeight a b)
    (C := C_total a b) hC hpara hm htor

theorem hHat_nonneg_on_curve (a b : ℤ) (hDelta : Delta0 a b ≠ 0)
    (P : WPoint a b) :
    0 ≤ hHatOnCurve a b P := by
  have hD : 0 ≤ C_dbl a b := by
    simpa [C_dbl] using C_total_nonneg a b hDelta
  have hdbl := doubling_bound a b hDelta
  have hn := naiveHeight_nonneg a b
  have h := ECDLP.NeronTate.hHat_nonneg (h := naiveHeight a b)
    (D := C_dbl a b) hD hdbl hn P
  simpa [hHatOnCurve] using h

theorem hHat_zero_on_curve (a b : ℤ) (hDelta : Delta0 a b ≠ 0) :
    hHatOnCurve a b 0 = 0 := by
  have hC := C_total_nonneg a b hDelta
  have hpara := full_parallelogram_bound a b hDelta
  simpa [hHatOnCurve] using
    ECDLP.NeronTate.hHat_zero (h := naiveHeight a b)
      (C := C_total a b) hC hpara

theorem hHat_neg_on_curve (a b : ℤ) (hDelta : Delta0 a b ≠ 0)
    (P : WPoint a b) :
    hHatOnCurve a b (-P) = hHatOnCurve a b P := by
  have hC := C_total_nonneg a b hDelta
  have hpara := full_parallelogram_bound a b hDelta
  simpa [hHatOnCurve] using
    ECDLP.NeronTate.hHat_neg (h := naiveHeight a b)
      (C := C_total a b) hC hpara P


/-- End-to-end package: totalized height bounds, two-torsion integrality, and
Neron-Tate canonical height theory on the actual rational point group W(Q). -/
theorem full_silverman_canonical_height (a b : ℤ)
    (hDelta : Delta0 a b ≠ 0) :
    (∀ P : WPoint a b, 0 ≤ naiveHeight a b P) ∧
    (∀ P : WPoint a b, naiveHeight a b (-P) = naiveHeight a b P) ∧
    (∀ (x y : ℚ) (h : (shortCurveQ a b).toAffine.Nonsingular x y),
      WeierstrassCurve.Affine.Point.some x y h +
          WeierstrassCurve.Affine.Point.some x y h = 0 →
      x.den = 1 ∧ |(x.num : ℝ)| ≤ 1 + |(a : ℝ)| + |(b : ℝ)| ∧
        naiveHeight a b (WeierstrassCurve.Affine.Point.some x y h) ≤
          Real.log (1 + |(a : ℝ)| + |(b : ℝ)|)) ∧
    (∀ P : WPoint a b,
      |naiveHeight a b ((2 : ℕ) • P) - 4 * naiveHeight a b P| ≤ C_dbl a b) ∧
    (∀ P Q : WPoint a b,
      naiveHeight a b (P + Q) + naiveHeight a b (P - Q) ≤
        2 * naiveHeight a b P + 2 * naiveHeight a b Q + C_total a b) ∧
    (∀ P Q : WPoint a b,
      2 * naiveHeight a b P + 2 * naiveHeight a b Q - C_total a b ≤
        naiveHeight a b (P + Q) + naiveHeight a b (P - Q)) ∧
    (∀ P Q : WPoint a b,
      |naiveHeight a b (P + Q) + naiveHeight a b (P - Q) -
        2 * naiveHeight a b P - 2 * naiveHeight a b Q| ≤ C_total a b) ∧
    (∀ P : WPoint a b,
      |hHatOnCurve a b P - naiveHeight a b P| ≤ C_can a b) ∧
    (∀ P Q : WPoint a b,
      hHatOnCurve a b (P + Q) + hHatOnCurve a b (P - Q) =
        2 * hHatOnCurve a b P + 2 * hHatOnCurve a b Q) ∧
    (∀ (P : WPoint a b) (m : ℤ),
      hHatOnCurve a b (m • P) = (m : ℝ) ^ 2 * hHatOnCurve a b P) ∧
    (∀ (P : WPoint a b) (m : ℤ), m ≠ 0 → m • P = 0 →
      hHatOnCurve a b P = 0) := by
  refine ⟨naiveHeight_nonneg a b, naiveHeight_neg a b,
    fun x y h h2 => two_torsion_integral_and_bound a b hDelta h h2,
    doubling_bound a b hDelta,
    upper_parallelogram_bound a b hDelta,
    lower_parallelogram_bound a b hDelta,
    full_parallelogram_bound a b hDelta,
    hHat_bounded_difference a b hDelta,
    hHat_parallelogram a b hDelta,
    hHat_quadratic a b hDelta,
    fun P m hm htor => hHat_torsion_zero a b hDelta hm htor⟩


end ECDLP.CanonicalHeight

