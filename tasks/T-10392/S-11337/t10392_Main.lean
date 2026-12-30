import Mathlib

/-!
# R1099.2 — Full multi-digit carry-sequence sphere-isolation norm gap

Zero-sorry Lean 4 formalization of the Stage 2 multi-digit norm-gap statement
for `wiki:elliptic-nets-l-half` (balanced-digit sphere isolation).

For an odd radix `B >= 3`, a balanced digit vector `x` (`|x_j| <= (B-1)/2`)
and a nonzero integer carry sequence `t` with `t_0 = t_k = 0`, the carry-shifted
digits `y_j = x_j + B * t_{j+1} - t_j` satisfy

  `sum_j y_j^2 >= sum_j x_j^2 + 2`.

The proof rests on the pointwise edge inequality
`|B*b - a| * (|B*b - a| - (B-1)) >= (B-2) * (b^2 - a^2)`,
with a strict `+2` surplus on the edge leaving a zero carry to a nonzero carry.
Summing over the digit edges telescopes the quadratic potential and yields the
gap `>= 2`.  Only standard axioms are used; no `sorry`, `native_decide`, or
custom axioms.
-/

namespace ECDLP.R1099Stage2

/-- Squared absolute value identity for integers. -/
lemma abs_mul_self (u : ℤ) : |u| * |u| = u ^ 2 := by
  by_cases h : 0 ≤ u
  · rw [abs_of_nonneg h]
    ring
  · have hneg : u < 0 := lt_of_not_ge h
    rw [abs_of_neg hneg]
    ring

/-- Telescoping finite sum of successive differences. -/
lemma sum_range_sub_int (k : ℕ) (g : ℕ → ℤ) :
    (Finset.range k).sum (fun j => g (j + 1) - g j) = g k - g 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- Pointwise edge inequality for the carry potential. -/
lemma step_ineq (B : ℕ) (hB3 : 3 ≤ B) (a b : ℤ) :
    |(B : ℤ) * b - a| * (|(B : ℤ) * b - a| - ((B : ℤ) - 1))
      ≥ ((B : ℤ) - 2) * (b ^ 2 - a ^ 2) := by
  have hB3z : (3 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB3
  have hmain : ∀ a b : ℤ, 0 ≤ b →
      |(B : ℤ) * b - a| * (|(B : ℤ) * b - a| - ((B : ℤ) - 1))
        ≥ ((B : ℤ) - 2) * (b ^ 2 - a ^ 2) := by
    intro a b hb0
    by_cases hbzero : b = 0
    · subst b
      have hu : (B : ℤ) * 0 - a = -a := by ring
      rw [hu, abs_neg]
      by_cases ha0 : a = 0
      · subst a
        simp
      · have hpos : (1 : ℤ) ≤ |a| := by
          have h1 : 0 < |a| := abs_pos.mpr ha0
          omega
        have hc : (2 : ℤ) ≤ (B : ℤ) - 1 := by linarith
        have hprod : 0 ≤ (|a|) * (|a| - 1) :=
          mul_nonneg (abs_nonneg a) (by linarith)
        have hmul : 0 ≤ ((B : ℤ) - 1) * (|a| * (|a| - 1)) :=
          mul_nonneg (by linarith) hprod
        have hsq := abs_mul_self a
        nlinarith
    · have hb1 : (1 : ℤ) ≤ b := by omega
      have hc : (2 : ℤ) ≤ (B : ℤ) - 1 := by linarith
      have hd : (1 : ℤ) ≤ (B : ℤ) - 2 := by linarith
      by_cases hle : |a| ≤ b
      · -- Case A: |a| <= b
        have hab : -b ≤ a ∧ a ≤ b := abs_le.mp hle
        have ha_le : a ≤ b := hab.2
        have ha_ge : -b ≤ a := hab.1
        by_cases hb1eq : b = 1
        · subst b
          have hacases : a = -1 ∨ a = 0 ∨ a = 1 := by omega
          rcases hacases with rfl | rfl | rfl
          · have hu_pos : 0 ≤ (B : ℤ) * 1 - (-1) := by linarith
            rw [abs_of_nonneg hu_pos]
            nlinarith
          · have hu_pos : 0 ≤ (B : ℤ) * 1 - 0 := by linarith
            rw [abs_of_nonneg hu_pos]
            nlinarith
          · have hu_pos : 0 ≤ (B : ℤ) * 1 - 1 := by linarith
            rw [abs_of_nonneg hu_pos]
            nlinarith
        · have hb2 : (2 : ℤ) ≤ b := by omega
          let u : ℤ := (B : ℤ) * b - a
          have hu_ge : ((B : ℤ) - 1) * b ≤ u := by
            dsimp [u]
            nlinarith
          have hcb_nonneg : 0 ≤ ((B : ℤ) - 1) * b :=
            mul_nonneg (by linarith) (by linarith)
          have hu_nonneg : 0 ≤ u := by linarith
          have huc_ge : ((B : ℤ) - 1) * (b - 1) ≤ u - ((B : ℤ) - 1) := by
            linarith
          have hprod_nonneg : 0 ≤ ((B : ℤ) - 1) * (b - 1) :=
            mul_nonneg (by linarith) (by linarith)
          have hprod_le : (((B : ℤ) - 1) * b) * (((B : ℤ) - 1) * (b - 1))
              ≤ u * (u - ((B : ℤ) - 1)) :=
            mul_le_mul hu_ge huc_ge hprod_nonneg hu_nonneg
          have hdom : ((B : ℤ) - 2) * b ^ 2
              ≤ (((B : ℤ) - 1) * b) * (((B : ℤ) - 1) * (b - 1)) := by
            have hc2d : 2 * ((B : ℤ) - 2) ≤ ((B : ℤ) - 1) ^ 2 := by
              nlinarith [sq_nonneg ((B : ℤ) - 2)]
            have hbb : 0 ≤ b * (b - 1) :=
              mul_nonneg (by linarith) (by linarith)
            have h1 : 2 * ((B : ℤ) - 2) * (b * (b - 1))
                ≤ ((B : ℤ) - 1) ^ 2 * (b * (b - 1)) :=
              mul_le_mul_of_nonneg_right hc2d hbb
            have hb2' : b ≤ 2 * (b - 1) := by linarith
            have hdnonneg : 0 ≤ (B : ℤ) - 2 := by linarith
            have hbb2 : b ^ 2 ≤ b * (2 * (b - 1)) := by
              have hbbpos : 0 ≤ b * (b - 2) :=
                mul_nonneg (by linarith) (by linarith)
              nlinarith [hbbpos]
            have h2 : ((B : ℤ) - 2) * b ^ 2
                ≤ ((B : ℤ) - 2) * (b * (2 * (b - 1))) :=
              mul_le_mul_of_nonneg_left hbb2 hdnonneg
            have h2' : ((B : ℤ) - 2) * (b * (2 * (b - 1)))
                = 2 * ((B : ℤ) - 2) * (b * (b - 1)) := by ring
            have h3 : ((B : ℤ) - 1) ^ 2 * (b * (b - 1))
                = (((B : ℤ) - 1) * b) * (((B : ℤ) - 1) * (b - 1)) := by ring
            linarith
          have hrhs_le : ((B : ℤ) - 2) * (b ^ 2 - a ^ 2)
              ≤ ((B : ℤ) - 2) * b ^ 2 := by
            have hdnonneg : 0 ≤ (B : ℤ) - 2 := by linarith
            have hda : 0 ≤ ((B : ℤ) - 2) * a ^ 2 :=
              mul_nonneg hdnonneg (sq_nonneg a)
            nlinarith
          have hu_abs : |u| = u := abs_of_nonneg hu_nonneg
          have hgoal : |u| * (|u| - ((B : ℤ) - 1))
              ≥ ((B : ℤ) - 2) * (b ^ 2 - a ^ 2) := by
            rw [hu_abs]
            linarith
          simpa [u] using hgoal
      · -- Case B: b < |a|
        have hlt : b < |a| := lt_of_not_ge hle
        by_cases ha_nonneg : 0 ≤ a
        · have ha_abs : |a| = a := abs_of_nonneg ha_nonneg
          rw [ha_abs] at hlt
          -- a > b >= 1
          have ha_gt_b : b < a := hlt
          let u : ℤ := (B : ℤ) * b - a
          have ha_ge_b1 : b + 1 ≤ a := by omega
          by_cases hbig : ((B : ℤ) - 1) ≤ |u|
          · have hf_nonneg : 0 ≤ |u| * (|u| - ((B : ℤ) - 1)) :=
              mul_nonneg (abs_nonneg u) (by linarith)
            have hrhs_nonpos : ((B : ℤ) - 2) * (b ^ 2 - a ^ 2) ≤ 0 := by
              have hdnonneg : 0 ≤ (B : ℤ) - 2 := by linarith
              have hba : 0 ≤ a - b := by linarith
              have hsum : 0 ≤ a + b := by linarith
              have hsq_nonneg : 0 ≤ a ^ 2 - b ^ 2 := by
                have hprod : 0 ≤ (a - b) * (a + b) := mul_nonneg hba hsum
                nlinarith
              have hsq_le : b ^ 2 - a ^ 2 ≤ 0 := by linarith
              exact mul_nonpos_of_nonneg_of_nonpos hdnonneg hsq_le
            have hgoal : |u| * (|u| - ((B : ℤ) - 1))
                ≥ ((B : ℤ) - 2) * (b ^ 2 - a ^ 2) := by
              linarith
            simpa [u] using hgoal
          · have hsmall : |u| < (B : ℤ) - 1 := lt_of_not_ge hbig
            have hs_le : |u| ≤ (B : ℤ) - 2 := by omega
            let s : ℤ := |u|
            have hs_nonneg : 0 ≤ s := abs_nonneg u
            let t : ℤ := ((B : ℤ) - 1) - s
            have ht_ge : 1 ≤ t := by
              dsimp [t]
              linarith
            -- u <= |u| = s, so a = B*b - u >= B - s = t + 1
            have hu_le_s : u ≤ s := by
              dsimp [s]
              exact le_abs_self u
            have ha_ge_t1 : t + 1 ≤ a := by
              dsimp [u] at hu_le_s
              dsimp [s] at hu_le_s
              dsimp [t, s]
              have hBb : (B : ℤ) ≤ (B : ℤ) * b := by
                have hb1' : 0 ≤ b - 1 := by linarith
                have h := mul_nonneg (by linarith : (0 : ℤ) ≤ (B : ℤ)) hb1'
                nlinarith
              linarith
            have hab_sq : 2 * t + 1 ≤ a ^ 2 - b ^ 2 := by
              have hb_le_am1 : b ≤ a - 1 := by omega
              have hstep1 : (a - 1) ^ 2 ≥ b ^ 2 := by
                have hprod : 0 ≤ (a - 1 - b) * (a - 1 + b) :=
                  mul_nonneg (by linarith) (by linarith)
                nlinarith
              have hstep2 : a ^ 2 - b ^ 2 ≥ 2 * a - 1 := by
                nlinarith
              nlinarith
            have hpoly : s * t ≤ ((B : ℤ) - 2) * (2 * t + 1) := by
              have hdiff : ((B : ℤ) - 2) * (2 * t + 1) - s * t
                  = t * ((B : ℤ) - 3) + ((B : ℤ) - 2) + t ^ 2 := by
                dsimp [s, t]
                ring
              have hterm1 : 0 ≤ t * ((B : ℤ) - 3) :=
                mul_nonneg (by linarith) (by linarith)
              have hterm2 : 0 ≤ (B : ℤ) - 2 := by linarith
              have hterm3 : 0 ≤ t ^ 2 := sq_nonneg t
              linarith
            have hrhs_bound : ((B : ℤ) - 2) * (2 * t + 1)
                ≤ ((B : ℤ) - 2) * (a ^ 2 - b ^ 2) := by
              have hdnonneg : 0 ≤ (B : ℤ) - 2 := by linarith
              exact mul_le_mul_of_nonneg_left hab_sq hdnonneg
            have hneg_goal : s * (s - ((B : ℤ) - 1))
                ≥ ((B : ℤ) - 2) * (b ^ 2 - a ^ 2) := by
              have hsneg : s - ((B : ℤ) - 1) = -t := by
                dsimp [t]
                ring
              rw [hsneg]
              have hst : s * (-t) = -(s * t) := by ring
              rw [hst]
              have hdiff2 : ((B : ℤ) - 2) * (b ^ 2 - a ^ 2)
                  = -(((B : ℤ) - 2) * (a ^ 2 - b ^ 2)) := by ring
              rw [hdiff2]
              linarith
            have hgoal : |u| * (|u| - ((B : ℤ) - 1))
                ≥ ((B : ℤ) - 2) * (b ^ 2 - a ^ 2) := by
              have hus : |u| = s := rfl
              rw [hus]
              exact hneg_goal
            simpa [u] using hgoal
        · -- a < 0, hence a < -b and u = B*b - a is large positive
          have ha_neg' : a < 0 := lt_of_not_ge ha_nonneg
          have ha_abs : |a| = -a := abs_of_neg ha_neg'
          rw [ha_abs] at hlt
          have ha_le : a ≤ -b - 1 := by omega
          let u : ℤ := (B : ℤ) * b - a
          have hu_gt : ((B : ℤ) - 1) < u := by
            dsimp [u]
            nlinarith [hB3z, hb1]
          have hu_nonneg : 0 ≤ u := by linarith
          have hf_nonneg : 0 ≤ u * (u - ((B : ℤ) - 1)) :=
            mul_nonneg hu_nonneg (by linarith)
          have hrhs_nonpos : ((B : ℤ) - 2) * (b ^ 2 - a ^ 2) ≤ 0 := by
            have hdnonneg : 0 ≤ (B : ℤ) - 2 := by linarith
            have hbpos : 0 < b := by linarith
            have hdiffpos : 0 < a ^ 2 - b ^ 2 := by
              have hprod : 0 < (-a - b) * (-a + b) :=
                mul_pos (by linarith) (by linarith)
              nlinarith
            have hsq_le : b ^ 2 - a ^ 2 ≤ 0 := by linarith
            exact mul_nonpos_of_nonneg_of_nonpos hdnonneg hsq_le
          have hu_abs : |u| = u := abs_of_nonneg hu_nonneg
          have hgoal : |u| * (|u| - ((B : ℤ) - 1))
              ≥ ((B : ℤ) - 2) * (b ^ 2 - a ^ 2) := by
            rw [hu_abs]
            linarith
          simpa [u] using hgoal
  rcases le_total 0 b with hb | hb
  · exact hmain a b hb
  · have hbpos : 0 ≤ -b := by linarith
    have h := hmain (-a) (-b) hbpos
    have h1 : (B : ℤ) * (-b) - (-a) = -((B : ℤ) * b - a) := by ring
    have h2 : |(B : ℤ) * (-b) - (-a)| = |(B : ℤ) * b - a| := by
      rw [h1, abs_neg]
    have h3 : (-b) ^ 2 - (-a) ^ 2 = b ^ 2 - a ^ 2 := by ring
    rw [h2, h3] at h
    exact h

/-- Strict boundary surplus: leaving a zero carry to a nonzero carry gains `+2`. -/
lemma step_ineq_zero (B : ℕ) (hB3 : 3 ≤ B) (b : ℤ) (hb : b ≠ 0) :
    |(B : ℤ) * b| * (|(B : ℤ) * b| - ((B : ℤ) - 1))
      ≥ ((B : ℤ) - 2) * (b ^ 2) + 2 := by
  have hB3z : (3 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB3
  let s : ℤ := |b|
  have hs : (1 : ℤ) ≤ s := by
    have h1 : 0 < |b| := abs_pos.mpr hb
    dsimp [s]
    omega
  have habs : |(B : ℤ) * b| = (B : ℤ) * s := by
    dsimp [s]
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℤ) ≤ (B : ℤ))]
  have hs_sq : s ^ 2 = b ^ 2 := by
    dsimp [s]
    simp
  rw [habs, ← hs_sq]
  have hBB : 0 ≤ (B : ℤ) * ((B : ℤ) - 1) := by
    have hBnonneg : 0 ≤ (B : ℤ) := by linarith
    have hBm1 : 0 ≤ (B : ℤ) - 1 := by linarith
    exact mul_nonneg hBnonneg hBm1
  have hinner : 0 ≤ s * ((B : ℤ) * ((B : ℤ) - 1)) + 2 * (s + 1) := by
    have h1 : 0 ≤ s * ((B : ℤ) * ((B : ℤ) - 1)) :=
      mul_nonneg (by linarith) hBB
    have h2 : 0 ≤ 2 * (s + 1) := by linarith
    linarith
  have hprod : 0 ≤ (s - 1) * (s * ((B : ℤ) * ((B : ℤ) - 1)) + 2 * (s + 1)) :=
    mul_nonneg (by linarith) hinner
  have hfactor : (B : ℤ) * s * ((B : ℤ) * s - ((B : ℤ) - 1))
      - (((B : ℤ) - 2) * s ^ 2 + 2)
      = (s - 1) * (s * ((B : ℤ) * ((B : ℤ) - 1)) + 2 * (s + 1)) := by
    ring
  linarith

/-- Balanced-digit one-coordinate lower bound. -/
lemma digit_gap_ge (B : ℕ) (_hB3 : 3 ≤ B) (x u : ℤ)
    (hx1 : 2 * x + 1 ≤ (B : ℤ))
    (hx2 : -((B : ℤ) - 1) ≤ 2 * x) :
    (x + u) ^ 2 - x ^ 2 ≥ |u| * (|u| - ((B : ℤ) - 1)) := by
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]
    have hcoef : 0 ≤ 2 * x + ((B : ℤ) - 1) := by linarith
    have hprod : 0 ≤ (2 * x + ((B : ℤ) - 1)) * u :=
      mul_nonneg hcoef hu
    nlinarith
  · have huneg : u < 0 := lt_of_not_ge hu
    rw [abs_of_neg huneg]
    have hcoef : 0 ≤ ((B : ℤ) - 1) - 2 * x := by linarith
    have hprod : ((B : ℤ) - 1 - 2 * x) * u ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoef (le_of_lt huneg)
    nlinarith

/-- Full multi-digit carry-sequence norm gap: for odd `B >= 3`, balanced digits
`x_j`, and a nonzero carry sequence `t` with `t_0 = t_k = 0`, the shifted
digits `y_j = x_j + B * t_{j+1} - t_j` satisfy
`sum_j y_j^2 >= sum_j x_j^2 + 2`. -/
theorem multi_digit_carry_norm_gap
    (B : ℕ) (hB : Odd B) (hB3 : 3 ≤ B)
    (k : ℕ) (x y t : ℕ → ℤ)
    (hx : ∀ j, j < k → 2 * x j + 1 ≤ (B : ℤ) ∧ -((B : ℤ) - 1) ≤ 2 * x j)
    (hy : ∀ j, j < k → y j = x j + (B : ℤ) * t (j + 1) - t j)
    (ht0 : t 0 = 0) (htk : t k = 0)
    (hne : ∃ j, j < k ∧ t (j + 1) ≠ 0) :
    (Finset.range k).sum (fun j => (y j) ^ 2)
      ≥ (Finset.range k).sum (fun j => (x j) ^ 2) + 2 := by
  have hB3z : (3 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB3
  have hBne2 : B ≠ 2 := by
    intro h
    rw [h] at hB
    norm_num at hB
  rcases hne with ⟨j0, hj0k, hj0ne⟩
  have hex : ∃ j, t (j + 1) ≠ 0 := ⟨j0, hj0ne⟩
  let m : ℕ := Nat.find hex
  have hm_ne : t (m + 1) ≠ 0 := Nat.find_spec hex
  have hm_lt_k : m < k := by
    by_contra hnot
    have hk_le : k ≤ m := by omega
    have hj0_lt_m : j0 < m := by omega
    exact (Nat.find_min hex hj0_lt_m) hj0ne
  have htm : t m = 0 := by
    by_cases hm0 : m = 0
    · rw [hm0]
      exact ht0
    · have hpos : 0 < m := Nat.pos_of_ne_zero hm0
      have hprev : m - 1 < m := Nat.sub_one_lt hm0
      have hnot : ¬ (t ((m - 1) + 1) ≠ 0) := Nat.find_min hex hprev
      have hrew : (m - 1) + 1 = m := Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)
      rw [hrew] at hnot
      exact not_not.mp hnot
  let F : ℕ → ℤ := fun j => (y j) ^ 2 - (x j) ^ 2
  let G : ℕ → ℤ := fun j => ((B : ℤ) - 2) * (t (j + 1) ^ 2 - t j ^ 2)
  have hpoint : ∀ j ∈ Finset.range k, F j ≥ G j + (if j = m then 2 else 0) := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    let u : ℤ := (B : ℤ) * t (j + 1) - t j
    have hxpair := hx j hjk
    have hdigit := digit_gap_ge B hB3 (x j) u hxpair.1 hxpair.2
    have hyj : y j = x j + u := by
      dsimp [u]
      rw [hy j hjk]
      ring
    have hF_eq : F j = (x j + u) ^ 2 - (x j) ^ 2 := by
      dsimp [F]
      rw [hyj]
    by_cases hjm : j = m
    · subst j
      have hstep := step_ineq_zero B hB3 (t (m + 1)) hm_ne
      have hu_eq : u = (B : ℤ) * t (m + 1) := by
        dsimp [u]
        rw [htm]
        ring
      have hf_eq : |u| * (|u| - ((B : ℤ) - 1))
          = |(B : ℤ) * t (m + 1)| * (|(B : ℤ) * t (m + 1)| - ((B : ℤ) - 1)) := by
        rw [hu_eq]
      have hGm : G m = ((B : ℤ) - 2) * (t (m + 1) ^ 2) := by
        dsimp [G]
        rw [htm]
        ring
      rw [hF_eq, hGm]
      simp
      linarith [hdigit, hstep, hf_eq]
    · have hstep := step_ineq B hB3 (t j) (t (j + 1))
      have hG_eq : G j = ((B : ℤ) - 2) * (t (j + 1) ^ 2 - t j ^ 2) := rfl
      have hchain : F j ≥ G j := by
        rw [hF_eq, hG_eq]
        exact le_trans (by simpa [u] using hstep) hdigit
      have hif : (if j = m then (2 : ℤ) else 0) = 0 := by simp [hjm]
      rw [hif, add_zero]
      exact hchain
  have hsum_le : (Finset.range k).sum F
      ≥ (Finset.range k).sum (fun j => G j + (if j = m then 2 else 0)) :=
    Finset.sum_le_sum hpoint
  have hm_mem : m ∈ Finset.range k := Finset.mem_range.mpr hm_lt_k
  have hind : (Finset.range k).sum (fun j => if j = m then (2 : ℤ) else 0) = 2 := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro j hj hjm
      simp [hjm]
    · intro hmnot
      exact absurd hm_mem hmnot
  have hsum_G : (Finset.range k).sum G = 0 := by
    dsimp [G]
    rw [← Finset.mul_sum]
    have htel := sum_range_sub_int k (fun i => t i ^ 2)
    rw [htel, htk, ht0]
    ring
  have hsum_rhs : (Finset.range k).sum (fun j => G j + (if j = m then 2 else 0))
      = (Finset.range k).sum G + 2 := by
    rw [Finset.sum_add_distrib, hind]
  rw [hsum_rhs, hsum_G] at hsum_le
  have hsum_F : (Finset.range k).sum F
      = (Finset.range k).sum (fun j => (y j) ^ 2)
        - (Finset.range k).sum (fun j => (x j) ^ 2) := by
    dsimp [F]
    rw [Finset.sum_sub_distrib]
  rw [hsum_F] at hsum_le
  linarith

/-- Stage 2 radix specialization `B = 2^m + 1` (`m >= 1`): the full
multi-digit carry-sequence norm gap holds for the elliptic-nets radix
`B = 2^{2*ceil(n/(2a))} + 1`. -/
theorem multi_digit_carry_norm_gap_two_pow_add_one
    (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (x y t : ℕ → ℤ)
    (hx : ∀ j, j < k →
      2 * x j + 1 ≤ (((2 ^ m + 1 : ℕ) : ℤ)) ∧
        -(((((2 ^ m + 1 : ℕ) : ℤ)) - 1)) ≤ 2 * x j)
    (hy : ∀ j, j < k →
      y j = x j + (((2 ^ m + 1 : ℕ) : ℤ)) * t (j + 1) - t j)
    (ht0 : t 0 = 0) (htk : t k = 0)
    (hne : ∃ j, j < k ∧ t (j + 1) ≠ 0) :
    (Finset.range k).sum (fun j => (y j) ^ 2)
      ≥ (Finset.range k).sum (fun j => (x j) ^ 2) + 2 := by
  apply multi_digit_carry_norm_gap (2 ^ m + 1)
  · refine ⟨2 ^ (m - 1), ?_⟩
    have hm' : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm']
    rw [pow_succ']
  · have h2 : (2 : ℕ) ≤ 2 ^ m := by
      have hm' : m = (m - 1) + 1 := by omega
      rw [hm', pow_succ']
      have h1 : (0 : ℕ) < 2 ^ (m - 1) := by positivity
      have h1' : (1 : ℕ) ≤ 2 ^ (m - 1) := Nat.succ_le_of_lt h1
      simpa using Nat.mul_le_mul_right 2 h1'
    omega
  · exact hx
  · exact hy
  · exact ht0
  · exact htk
  · exact hne

end ECDLP.R1099Stage2

namespace ECDLP.R10392

/-- Shift the range sum by one digit, factoring out the radix `B`. -/
lemma sum_range_succ_shift (B : ℕ) (k : ℕ) (d : ℕ → ℤ) :
    (Finset.range (k + 1)).sum (fun j => d j * (B : ℤ) ^ j)
      = d 0 + (B : ℤ) * (Finset.range k).sum
          (fun j => d (j + 1) * (B : ℤ) ^ j) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      rw [pow_succ]
      ring

/-- Generalized carry reconstruction: if the weighted digit sum equals `-c`,
there is an integer carry sequence starting at `c` and ending at `0`. -/
theorem exists_carry_of_sum_eq_neg
    (B : ℕ) (k : ℕ) (d : ℕ → ℤ) (c : ℤ)
    (hsum : (Finset.range k).sum (fun j => d j * (B : ℤ) ^ j) = -c) :
    ∃ t : ℕ → ℤ, t 0 = c ∧ t k = 0 ∧
      ∀ j, j < k → d j = (B : ℤ) * t (j + 1) - t j := by
  induction k generalizing d c with
  | zero =>
      have hc : c = 0 := by
        simp at hsum
        linarith
      refine ⟨fun _ => 0, ?_, ?_, ?_⟩
      · simp [hc]
      · simp
      · intro j hj
        omega
  | succ k ih =>
      let S : ℤ := (Finset.range k).sum
        (fun j => d (j + 1) * (B : ℤ) ^ j)
      let c' : ℤ := -S
      have hsuffix :
          (Finset.range k).sum
              (fun j => (fun n => d (n + 1)) j * (B : ℤ) ^ j) = -c' := by
        simp [c', S]
      obtain ⟨t', ht'0, ht'k, ht'rel⟩ :=
        ih (fun n => d (n + 1)) c' hsuffix
      refine ⟨fun n => if n = 0 then c else t' (n - 1), ?_, ?_, ?_⟩
      · simp
      · have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
        simp [ht'k]
      · intro j hj
        rcases j with _ | j'
        · have hd0 : d 0 + (B : ℤ) * S = -c := by
            have h := hsum
            rw [sum_range_succ_shift B k d] at h
            exact h
          have ht0' : t' 0 = -S := by
            simpa [c'] using ht'0
          have hgoal : d 0 = (B : ℤ) * t' 0 - c := by
            rw [ht0']
            linarith
          simpa using hgoal
        · have hj' : j' < k := by omega
          have hrel := ht'rel j' hj'
          have h1 : j' + 1 ≠ 0 := Nat.succ_ne_zero j'
          have h2 : j' + 1 + 1 ≠ 0 := Nat.succ_ne_zero (j' + 1)
          have hgoal : d (j' + 1) = (B : ℤ) * t' (j' + 1) - t' j' := hrel
          simpa [h1, h2, Nat.add_sub_cancel] using hgoal

/-- Carry reconstruction for two equal-value integer digit vectors. -/
theorem exists_carry_of_sum_eq_zero
    (B : ℕ) (k : ℕ) (d : ℕ → ℤ)
    (hsum : (Finset.range k).sum (fun j => d j * (B : ℤ) ^ j) = 0) :
    ∃ t : ℕ → ℤ, t 0 = 0 ∧ t k = 0 ∧
      ∀ j, j < k → d j = (B : ℤ) * t (j + 1) - t j := by
  simpa using exists_carry_of_sum_eq_neg B k d 0 (by simpa using hsum)

/-- Criterion 2: equal represented integers admit zero-endpoint integer carries
`y_j = x_j + B * t_{j+1} - t_j`. -/
theorem carry_exists
    (B : ℕ) (k : ℕ) (x y : ℕ → ℤ)
    (hxy : (Finset.range k).sum (fun j => x j * (B : ℤ) ^ j)
        = (Finset.range k).sum (fun j => y j * (B : ℤ) ^ j)) :
    ∃ t : ℕ → ℤ, t 0 = 0 ∧ t k = 0 ∧
      ∀ j, j < k → y j = x j + (B : ℤ) * t (j + 1) - t j := by
  let d : ℕ → ℤ := fun j => y j - x j
  have hsum : (Finset.range k).sum (fun j => d j * (B : ℤ) ^ j) = 0 := by
    dsimp [d]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← hxy]
    ring
  obtain ⟨t, ht0, htk, htrel⟩ :=
    exists_carry_of_sum_eq_zero B k d hsum
  refine ⟨t, ht0, htk, ?_⟩
  intro j hj
  have h := htrel j hj
  dsimp [d] at h
  linarith

/-- Criterion 3 (gap form): a balanced `x` has squared-norm gap at least `2`
against every distinct integer representation `y` of the same value. -/
theorem balanced_unique_norm_gap
    (B : ℕ) (hB : Odd B) (hB3 : 3 ≤ B) (k : ℕ) (x y : ℕ → ℤ)
    (hx : ∀ j, j < k →
      2 * x j + 1 ≤ (B : ℤ) ∧ -((B : ℤ) - 1) ≤ 2 * x j)
    (hxy : (Finset.range k).sum (fun j => x j * (B : ℤ) ^ j)
        = (Finset.range k).sum (fun j => y j * (B : ℤ) ^ j))
    (hne : ∃ j, j < k ∧ y j ≠ x j) :
    (Finset.range k).sum (fun j => (y j) ^ 2)
      ≥ (Finset.range k).sum (fun j => (x j) ^ 2) + 2 := by
  obtain ⟨t, ht0, htk, htrel⟩ := carry_exists B k x y hxy
  have hcarry : ∃ j, j < k ∧ t (j + 1) ≠ 0 := by
    by_contra hno
    have hall : ∀ j ≤ k, t j = 0 := by
      intro j hj
      induction j with
      | zero => exact ht0
      | succ m ih =>
          by_contra htm
          exact hno ⟨m, by omega, htm⟩
    rcases hne with ⟨j, hj, hyx⟩
    have hrel := htrel j hj
    have ht1 : t (j + 1) = 0 := hall (j + 1) (by omega)
    have htj : t j = 0 := hall j (by omega)
    rw [ht1, htj] at hrel
    norm_num at hrel
    exact hyx hrel
  exact ECDLP.R1099Stage2.multi_digit_carry_norm_gap
    B hB hB3 k x y t hx htrel ht0 htk hcarry

/-- Criterion 3 (uniqueness form): a balanced `x` is the unique squared-norm
minimizer among all integer representations of the same value. -/
theorem balanced_unique_minimizer
    (B : ℕ) (hB : Odd B) (hB3 : 3 ≤ B) (k : ℕ) (x y : ℕ → ℤ)
    (hx : ∀ j, j < k →
      2 * x j + 1 ≤ (B : ℤ) ∧ -((B : ℤ) - 1) ≤ 2 * x j)
    (hxy : (Finset.range k).sum (fun j => x j * (B : ℤ) ^ j)
        = (Finset.range k).sum (fun j => y j * (B : ℤ) ^ j))
    (hle : (Finset.range k).sum (fun j => (y j) ^ 2)
        ≤ (Finset.range k).sum (fun j => (x j) ^ 2)) :
    ∀ j, j < k → y j = x j := by
  by_contra hnot
  have hne : ∃ j, j < k ∧ y j ≠ x j := by
    by_contra hno
    apply hnot
    intro j hj
    by_contra hyx
    exact hno ⟨j, hj, hyx⟩
  have hgap := balanced_unique_norm_gap B hB hB3 k x y hx hxy hne
  linarith

end ECDLP.R10392
