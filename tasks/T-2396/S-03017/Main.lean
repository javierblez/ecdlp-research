import Mathlib

/-!
# T-2396 (partial): finite forking identities and algebraic extraction lemmas

This file formalizes Pillar 1 (finite row-variance forking identity, sharp
Pointcheval–Stern heavy-row splitting lemma with equality characterization) and the
algebraic core of Pillars 4 and 5 (Schnorr / Okamoto / G6-orbit extraction identities
in a field, and the G6 eigenvalue fact `u^2 + u + 1 = 0 → u^6 = 1`).
-/

open Finset

namespace ECDLPForking

section Pillar1

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- Number of accepting challenges in row `a`. -/
def rowCount (E : α → β → Bool) (a : α) : ℕ :=
  (univ.filter (fun b => E a b = true)).card

/-- Row acceptance probability (rational). -/
noncomputable def rowProb (E : α → β → Bool) (a : α) : ℚ :=
  (rowCount E a : ℚ) / (Fintype.card β : ℚ)

/-- Overall acceptance probability. -/
noncomputable def acc (E : α → β → Bool) : ℚ :=
  (∑ a : α, rowProb E a) / (Fintype.card α : ℚ)

/-- Forking probability: probability that two distinct challenges both accept. -/
noncomputable def frk (E : α → β → Bool) : ℚ :=
  (∑ a : α, ((rowProb E a) ^ 2 - rowProb E a / (Fintype.card β : ℚ))) /
    (Fintype.card α : ℚ)

/-- Variance of the row acceptance probability. -/
noncomputable def rowVar (E : α → β → Bool) : ℚ :=
  (∑ a : α, (rowProb E a - acc E) ^ 2) / (Fintype.card α : ℚ)

lemma rowProb_nonneg (E : α → β → Bool) (a : α) : 0 ≤ rowProb E a := by
  unfold rowProb
  positivity

lemma rowProb_le_one (E : α → β → Bool) (a : α) (hβ : 0 < Fintype.card β) :
    rowProb E a ≤ 1 := by
  unfold rowProb rowCount
  have h1 : ((univ.filter (fun b => E a b = true)).card : ℚ) ≤ (Fintype.card β : ℚ) := by
    exact_mod_cast Finset.card_filter_le univ (fun b => E a b = true)
  have h2 : (0 : ℚ) < (Fintype.card β : ℚ) := by exact_mod_cast hβ
  rw [div_le_one h2]
  exact h1

/-- **Pillar 1, exact finite row-variance forking identity**:
`frk E = acc E * (acc E - 1/|β|) + Var_a(rowProb)`. -/
theorem frk_identity (E : α → β → Bool) (hα : (Fintype.card α : ℚ) ≠ 0)
    (hβ : (Fintype.card β : ℚ) ≠ 0) :
    frk E = acc E * (acc E - 1 / (Fintype.card β : ℚ)) + rowVar E := by
  set n : ℚ := (Fintype.card α : ℚ) with hn
  set B : ℚ := (Fintype.card β : ℚ) with hB
  set S : ℚ := ∑ a : α, rowProb E a with hS
  set Q : ℚ := ∑ a : α, (rowProb E a) ^ 2 with hQ
  have hacc : acc E = S / n := rfl
  have hfrk : frk E = (Q - S / B) / n := by
    unfold frk
    rw [hn, hB, hQ, hS]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_div]
  have hsumvar : (∑ a : α, (rowProb E a - acc E) ^ 2) =
      Q - 2 * acc E * S + n * (acc E) ^ 2 := by
    have hterm : ∀ a : α, (rowProb E a - acc E) ^ 2 =
        (rowProb E a) ^ 2 - 2 * acc E * rowProb E a + (acc E) ^ 2 := by
      intro a; ring
    rw [Finset.sum_congr rfl (fun a _ => hterm a)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hvar : rowVar E = (Q - 2 * acc E * S + n * (acc E) ^ 2) / n := by
    unfold rowVar
    rw [hsumvar, hn]
  rw [hfrk, hvar, hacc]
  field_simp
  ring

/-- **Pillar 1, sharp Pointcheval–Stern heavy-row splitting lemma**:
if `0 < acc E ≤ 1`, the fraction of rows with `rowProb ≥ acc E / 2` is at least
`acc E / (2 - acc E)` (in particular at least `acc E / 2`). -/
theorem splitting_lemma (E : α → β → Bool) (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (hμ0 : 0 < acc E) (hμ1 : acc E ≤ 1) :
    acc E / (2 - acc E) ≤
      ((univ.filter (fun a => acc E / 2 ≤ rowProb E a)).card : ℚ) / (Fintype.card α : ℚ) := by
  have hn0 : (0 : ℚ) < (Fintype.card α : ℚ) := by exact_mod_cast hα
  have hsum : (∑ a : α, rowProb E a) = (Fintype.card α : ℚ) * acc E := by
    unfold acc
    field_simp
  set H : Finset α := univ.filter (fun a => acc E / 2 ≤ rowProb E a) with hH
  set h : ℚ := (H.card : ℚ) with hh
  have hsplit : (∑ a : α, rowProb E a) = (∑ a ∈ H, rowProb E a) +
      (∑ a ∈ univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a)), rowProb E a) := by
    rw [hH, Finset.sum_filter_add_sum_filter_not]
  have hHle : (∑ a ∈ H, rowProb E a) ≤ h := by
    calc (∑ a ∈ H, rowProb E a) ≤ ∑ _a ∈ H, (1 : ℚ) :=
          Finset.sum_le_sum (fun a _ => rowProb_le_one E a hβ)
      _ = h := by simp [hh]
  have hcard : (univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a))).card =
      Fintype.card α - H.card := by
    rw [hH]
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset α))
      (p := fun a => acc E / 2 ≤ rowProb E a)
    rw [Finset.card_univ] at this
    omega
  have hHcle : (∑ a ∈ univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a)), rowProb E a)
      ≤ ((Fintype.card α : ℚ) - h) * (acc E / 2) := by
    calc (∑ a ∈ univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a)), rowProb E a)
        ≤ ∑ _a ∈ univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a)), (acc E / 2) := by
          apply Finset.sum_le_sum
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          exact le_of_lt (lt_of_not_ge ha)
      _ = ((univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a))).card : ℚ) * (acc E / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Fintype.card α : ℚ) - h) * (acc E / 2) := by
          rw [hcard]
          have hle : H.card ≤ Fintype.card α := by
            rw [hH]; exact Finset.card_filter_le _ _
          rw [hh, Nat.cast_sub hle]
  have hbound : (Fintype.card α : ℚ) * acc E ≤
      h + ((Fintype.card α : ℚ) - h) * (acc E / 2) := by
    have := hsplit
    rw [hsum] at this
    linarith
  have h2μ : (0 : ℚ) < 2 - acc E := by linarith
  field_simp
  nlinarith [hbound, hn0, h2μ]

/-- **Pillar 1, equality characterization**: under `0 < acc E ≤ 1`, equality in the sharp
splitting bound holds if and only if `acc E = 1` (every row accepts every challenge). -/
theorem splitting_equality (E : α → β → Bool) (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (hμ0 : 0 < acc E) (hμ1 : acc E ≤ 1) :
    ((univ.filter (fun a => acc E / 2 ≤ rowProb E a)).card : ℚ) / (Fintype.card α : ℚ)
        = acc E / (2 - acc E) ↔ acc E = 1 := by
  have hn0 : (0 : ℚ) < (Fintype.card α : ℚ) := by exact_mod_cast hα
  have hsum : (∑ a : α, rowProb E a) = (Fintype.card α : ℚ) * acc E := by
    unfold acc; field_simp
  let H : Finset α := univ.filter (fun a => acc E / 2 ≤ rowProb E a)
  have hsplit : (∑ a : α, rowProb E a) = (∑ a ∈ H, rowProb E a) +
      (∑ a ∈ univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a)), rowProb E a) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hHle : (∑ a ∈ H, rowProb E a) ≤ (H.card : ℚ) := by
    calc (∑ a ∈ H, rowProb E a) ≤ ∑ _a ∈ H, (1 : ℚ) :=
          Finset.sum_le_sum (fun a _ => rowProb_le_one E a hβ)
      _ = (H.card : ℚ) := by simp
  have hHcard_le : H.card ≤ Fintype.card α := by
    rw [show H = univ.filter (fun a => acc E / 2 ≤ rowProb E a) from rfl]
    exact Finset.card_filter_le _ _
  have hcard : (univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a))).card =
      Fintype.card α - H.card := by
    change (univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a))).card =
      Fintype.card α - (univ.filter (fun a => acc E / 2 ≤ rowProb E a)).card
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset α))
      (p := fun a => acc E / 2 ≤ rowProb E a)
    rw [Finset.card_univ] at this
    omega
  have hHcle : (∑ a ∈ univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a)), rowProb E a)
      ≤ ((Fintype.card α : ℚ) - (H.card : ℚ)) * (acc E / 2) := by
    calc (∑ a ∈ univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a)), rowProb E a)
        ≤ ∑ _a ∈ univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a)), (acc E / 2) := by
          apply Finset.sum_le_sum
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          exact le_of_lt (lt_of_not_ge ha)
      _ = ((univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a))).card : ℚ) * (acc E / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Fintype.card α : ℚ) - (H.card : ℚ)) * (acc E / 2) := by
          rw [hcard, Nat.cast_sub hHcard_le]
  have hbound : (Fintype.card α : ℚ) * acc E ≤
      (H.card : ℚ) + ((Fintype.card α : ℚ) - (H.card : ℚ)) * (acc E / 2) := by
    have := hsplit
    rw [hsum] at this
    linarith
  constructor
  · intro heq
    have h2μ : (0 : ℚ) < 2 - acc E := by linarith
    have hh_eq : (H.card : ℚ) = (Fintype.card α : ℚ) * acc E / (2 - acc E) := by
      rw [eq_div_iff (ne_of_gt h2μ)]
      have h1 := heq
      change (H.card : ℚ) / (Fintype.card α : ℚ) = acc E / (2 - acc E) at h1
      field_simp at h1
      linarith [h1]
    have htight : (Fintype.card α : ℚ) * acc E =
        (H.card : ℚ) + ((Fintype.card α : ℚ) - (H.card : ℚ)) * (acc E / 2) := by
      rw [hh_eq]; field_simp; ring
    have hHc_eq : (∑ a ∈ univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a)), rowProb E a)
        = ((Fintype.card α : ℚ) - (H.card : ℚ)) * (acc E / 2) := by
      have := hsplit
      rw [hsum] at this
      linarith [hHle]
    have hHc_empty : (univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a))) = ∅ := by
      by_contra hne
      have hlt : (∑ a ∈ univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a)), rowProb E a)
          < ((univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a))).card : ℚ) * (acc E / 2) := by
        have h1 : (∑ a ∈ univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a)), rowProb E a)
            < ∑ _a ∈ univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a)), (acc E / 2) := by
          apply Finset.sum_lt_sum
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact le_of_lt (lt_of_not_ge ha)
          · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
            refine ⟨a, ha, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact lt_of_not_ge ha
        calc (∑ a ∈ univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a)), rowProb E a)
            < ∑ _a ∈ univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a)), (acc E / 2) := h1
          _ = ((univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a))).card : ℚ) * (acc E / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hcardq : ((univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a))).card : ℚ)
          = (Fintype.card α : ℚ) - (H.card : ℚ) := by
        rw [hcard, Nat.cast_sub hHcard_le]
      rw [hcardq] at hlt
      linarith
    have hcardH : H.card = Fintype.card α := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset α))
        (p := fun a => acc E / 2 ≤ rowProb E a)
      rw [Finset.card_univ] at this
      rw [hHc_empty, Finset.card_empty] at this
      omega
    have hhn : (H.card : ℚ) = (Fintype.card α : ℚ) := by exact_mod_cast hcardH
    rw [hhn] at hh_eq
    have hne : (Fintype.card α : ℚ) ≠ 0 := ne_of_gt hn0
    field_simp at hh_eq
    linarith
  · intro h1
    have hrow : ∀ a : α, rowProb E a = 1 := by
      intro a
      have hsum1 : (∑ b : α, rowProb E b) = (Fintype.card α : ℚ) := by
        rw [hsum, h1]; ring
      by_contra hne
      have hlt : rowProb E a < 1 := lt_of_le_of_ne (rowProb_le_one E a hβ) hne
      have hstrict : (∑ c : α, rowProb E c) < ∑ _c : α, (1 : ℚ) := by
        apply Finset.sum_lt_sum
        · intro c _; exact rowProb_le_one E c hβ
        · exact ⟨a, Finset.mem_univ a, hlt⟩
      simp at hstrict
      linarith
    have hHuniv : H = univ := by
      rw [show H = univ.filter (fun a => acc E / 2 ≤ rowProb E a) from rfl]
      apply Finset.filter_true_of_mem
      intro a _
      rw [h1, hrow a]
      norm_num
    change (H.card : ℚ) / (Fintype.card α : ℚ) = acc E / (2 - acc E)
    rw [hHuniv, Finset.card_univ, h1]
    have hne : (Fintype.card α : ℚ) ≠ 0 := ne_of_gt hn0
    field_simp
    norm_num

end Pillar1

section Extraction

variable {K : Type*} [Field K]

/-- **Pillar 4, Schnorr extraction**: two accepting transcripts with the same nonce `k`
and distinct challenges recover the secret `x = (s1 - s2)/(c1 - c2)`. -/
theorem schnorr_extract {k c1 c2 s1 s2 x : K} (hc : c1 ≠ c2)
    (h1 : s1 = k + c1 * x) (h2 : s2 = k + c2 * x) :
    x = (s1 - s2) / (c1 - c2) := by
  rw [h1, h2]
  field_simp
  ring

/-- **Pillar 4, Okamoto 2-generator extraction**: recovers `x1 + w*x2`. -/
theorem okamoto_extract {k c1 c2 s1 s2 x1 x2 w : K} (hc : c1 ≠ c2)
    (h1 : s1 = k + c1 * (x1 + w * x2)) (h2 : s2 = k + c2 * (x1 + w * x2)) :
    x1 + w * x2 = (s1 - s2) / (c1 - c2) := by
  rw [h1, h2]
  field_simp
  ring

/-- **Pillar 5, G6-orbit extraction**: two orbit-scaled accepting transcripts with
`u2*(s1 - c1*x) = u1*(s2 - c2*x)` and `u2*c1 - u1*c2 ≠ 0` recover
`x = (u2*s1 - u1*s2)/(u2*c1 - u1*c2)`. -/
theorem g6_orbit_extract {u1 u2 c1 c2 s1 s2 x : K} (hden : u2 * c1 - u1 * c2 ≠ 0)
    (h : u2 * (s1 - c1 * x) = u1 * (s2 - c2 * x)) :
    x = (u2 * s1 - u1 * s2) / (u2 * c1 - u1 * c2) := by
  field_simp
  linear_combination -h

/-- **Pillar 4, end-to-end 2-rewind soundness**: the extracted value satisfies both
accepting verification equations. -/
theorem two_rewind_soundness {k c1 c2 s1 s2 x : K} (hc : c1 ≠ c2)
    (h1 : s1 = k + c1 * x) (h2 : s2 = k + c2 * x) :
    s1 = k + c1 * ((s1 - s2) / (c1 - c2)) ∧ s2 = k + c2 * ((s1 - s2) / (c1 - c2)) := by
  have hx : x = (s1 - s2) / (c1 - c2) := schnorr_extract hc h1 h2
  rw [← hx]
  exact ⟨h1, h2⟩

/-- **Pillar 5, G6 eigenvalue fact**: a root of `u^2 + u + 1` satisfies `u^3 = 1` and `u^6 = 1`. -/
theorem g6_eigenvalue {u : K} (h : u ^ 2 + u + 1 = 0) : u ^ 6 = 1 := by
  have h3 : u ^ 3 = 1 := by
    have : u ^ 3 - 1 = (u - 1) * (u ^ 2 + u + 1) := by ring
    rw [h, mul_zero] at this
    exact sub_eq_zero.mp this
  calc u ^ 6 = (u ^ 3) ^ 2 := by ring
    _ = 1 := by rw [h3]; ring

/-- The extraction identities instantiate over `ZMod r` for prime `r` (prime-order ECDLP). -/
example (r : ℕ) [Fact (Nat.Prime r)] {k c1 c2 s1 s2 x : ZMod r} (hc : c1 ≠ c2)
    (h1 : s1 = k + c1 * x) (h2 : s2 = k + c2 * x) :
    x = (s1 - s2) / (c1 - c2) := schnorr_extract hc h1 h2


section KForking

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- k-fork probability: probability that `k` i.i.d. uniform challenges are distinct and all
accept in the same row, `E_a[∏_{i<k}(rowProb a - i/|β|)]`. -/
noncomputable def frkK (E : α → β → Bool) (k : ℕ) : ℚ :=
  (∑ a : α, ∏ i ∈ Finset.range k, (rowProb E a - (i : ℚ) / (Fintype.card β : ℚ))) /
    (Fintype.card α : ℚ)

theorem frkK_one (E : α → β → Bool) : frkK E 1 = acc E := by
  unfold frkK acc
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp

theorem frkK_two (E : α → β → Bool) : frkK E 2 = frk E := by
  unfold frkK frk
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp [Finset.prod_range_succ]
  ring

/-- Falling factorial identity: `∏_{i<3}(rowProb a - i/|β|) = m(m-1)(m-2)/|β|^3`. -/
theorem fall3_eq (E : α → β → Bool) (a : α) (hβ : (Fintype.card β : ℚ) ≠ 0) :
    ∏ i ∈ Finset.range 3, (rowProb E a - (i : ℚ) / (Fintype.card β : ℚ)) =
      ((rowCount E a : ℚ) * ((rowCount E a : ℚ) - 1) * ((rowCount E a : ℚ) - 2)) /
        (Fintype.card β : ℚ) ^ 3 := by
  unfold rowProb
  simp [Finset.prod_range_succ]
  field_simp

/-- The cubic falling factorial `f(x) = x(x-1)(x-2)` has nonnegative discrete second
difference `f(m+2) - 2 f(m+1) + f(m) = 6m`. -/
theorem fall3_second_diff (m : ℚ) :
    (m + 2) * (m + 2 - 1) * (m + 2 - 2) - 2 * ((m + 1) * (m + 1 - 1) * (m + 1 - 2)) +
      m * (m - 1) * (m - 2) = 6 * m := by ring

/-- Subgradient inequality for the cubic falling factorial: for integers `m` and `j ≥ 1`,
`f(m) ≥ f(j) + (m - j)(f(j+1) - f(j))`. -/
theorem fall3_subgrad (m j : ℕ) (hj : 1 ≤ j) :
    (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) ≥
      (j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2) +
        ((m : ℚ) - (j : ℚ)) * (((j : ℚ) + 1) * ((j : ℚ) + 1 - 1) * ((j : ℚ) + 1 - 2) -
          (j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2)) := by
  have hdiff : ((j : ℚ) + 1) * ((j : ℚ) + 1 - 1) * ((j : ℚ) + 1 - 2) -
      (j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2) = 3 * (j : ℚ) * ((j : ℚ) - 1) := by ring
  rw [hdiff]
  have hfact : (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) -
      (j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2) -
        ((m : ℚ) - (j : ℚ)) * (3 * (j : ℚ) * ((j : ℚ) - 1)) =
      ((m : ℚ) - (j : ℚ)) * ((m : ℚ) - (j : ℚ) - 1) * ((m : ℚ) - (j : ℚ) - 2 + 3 * (j : ℚ)) := by
    ring
  have hj1 : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
  by_cases hjm : (j : ℚ) ≤ (m : ℚ)
  · -- d = m - j ≥ 0
    have hd : (0 : ℚ) ≤ (m : ℚ) - (j : ℚ) := by linarith
    have hprod : (0 : ℚ) ≤ ((m : ℚ) - (j : ℚ)) * ((m : ℚ) - (j : ℚ) - 1) *
        ((m : ℚ) - (j : ℚ) - 2 + 3 * (j : ℚ)) := by
      by_cases h1 : (m : ℚ) - (j : ℚ) < 1
      · -- d = m - j is an integer in [0,1), hence d = 0
        have hdm : (m : ℚ) - (j : ℚ) = 0 := by
          have hlt : (m : ℚ) < (j : ℚ) + 1 := by linarith
          have hlt' : m < j + 1 := by exact_mod_cast hlt
          have : m ≤ j := by omega
          have hle : (m : ℚ) ≤ (j : ℚ) := by exact_mod_cast this
          linarith
        rw [hdm]
        norm_num
      · push_neg at h1
        have hd1 : (0 : ℚ) ≤ (m : ℚ) - (j : ℚ) - 1 := by linarith
        have hd2 : (0 : ℚ) ≤ (m : ℚ) - (j : ℚ) - 2 + 3 * (j : ℚ) := by linarith
        exact mul_nonneg (mul_nonneg hd hd1) hd2
    linarith [hfact, hprod]
  · -- m < j: d ≤ -1
    have hd : (m : ℚ) - (j : ℚ) < 0 := by linarith
    have hd1 : (m : ℚ) - (j : ℚ) - 1 ≤ 0 := by linarith
    have hd2 : (0 : ℚ) ≤ (m : ℚ) - (j : ℚ) - 2 + 3 * (j : ℚ) := by linarith
    have hprod : (0 : ℚ) ≤ ((m : ℚ) - (j : ℚ)) * ((m : ℚ) - (j : ℚ) - 1) *
        ((m : ℚ) - (j : ℚ) - 2 + 3 * (j : ℚ)) :=
      mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (le_of_lt hd) hd1) hd2
    linarith [hfact, hprod]

/-- Chord inequality for the cubic falling factorial: for `j ≥ 1` and `θ ∈ [0,1]`,
`f(j+θ) ≤ (1-θ) f(j) + θ f(j+1)`. -/
theorem fall3_chord (j : ℕ) (hj : 1 ≤ j) (θ : ℚ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ((j : ℚ) + θ) * ((j : ℚ) + θ - 1) * ((j : ℚ) + θ - 2) ≤
      (1 - θ) * ((j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2)) +
        θ * (((j : ℚ) + 1) * ((j : ℚ) + 1 - 1) * ((j : ℚ) + 1 - 2)) := by
  have hj1 : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
  have hdiff : (1 - θ) * ((j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2)) +
      θ * (((j : ℚ) + 1) * ((j : ℚ) + 1 - 1) * ((j : ℚ) + 1 - 2)) -
      ((j : ℚ) + θ) * ((j : ℚ) + θ - 1) * ((j : ℚ) + θ - 2) =
      θ * (1 - θ) * (3 * (j : ℚ) - 2 + θ) := by ring
  have hsq : (0 : ℚ) ≤ θ * (1 - θ) * (3 * (j : ℚ) - 2 + θ) := by
    apply mul_nonneg (mul_nonneg h0 (by linarith))
    linarith
  linarith [hdiff, hsq]

/-- **Pillar 3, k = 3 single-query special-soundness lower bound**: if `acc E ≥ 2/|β|`, then
the 3-fork probability is at least `acc E * (acc E - 1/|β|) * (acc E - 2/|β|)`. -/
theorem frkK_three_ge (E : α → β → Bool) (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (hacc : 2 / (Fintype.card β : ℚ) ≤ acc E) :
    frkK E 3 ≥ acc E * (acc E - 1 / (Fintype.card β : ℚ)) *
      (acc E - 2 / (Fintype.card β : ℚ)) := by
  set n : ℚ := (Fintype.card α : ℚ) with hn
  set B : ℚ := (Fintype.card β : ℚ) with hB
  have hn0 : (0 : ℚ) < n := by rw [hn]; exact_mod_cast hα
  have hB0 : (0 : ℚ) < B := by rw [hB]; exact_mod_cast hβ
  set m : α → ℕ := fun a => rowCount E a with hm
  have hsum_m : (∑ a : α, (m a : ℚ)) = n * (B * acc E) := by
    have hrow : ∀ a : α, rowProb E a = (m a : ℚ) / B := by
      intro a; unfold rowProb; rw [hm, hB]
    have h1 : (∑ a : α, rowProb E a) = (∑ a : α, (m a : ℚ)) / B := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun a _ => hrow a)
    have h2 : acc E = ((∑ a : α, (m a : ℚ)) / B) / n := by
      rw [← h1]; rfl
    have hBne : B ≠ 0 := ne_of_gt hB0
    have hne : n ≠ 0 := ne_of_gt hn0
    rw [h2]
    field_simp
  -- rewrite frkK E 3 as (Σ f(m a)) / (n * B^3)
  have hfrk : frkK E 3 = (∑ a : α, (m a : ℚ) * ((m a : ℚ) - 1) * ((m a : ℚ) - 2)) /
      (n * B ^ 3) := by
    unfold frkK
    rw [← hn, ← hB]
    have hterm : ∀ a : α, ∏ i ∈ Finset.range 3, (rowProb E a - (i : ℚ) / B) =
        ((m a : ℚ) * ((m a : ℚ) - 1) * ((m a : ℚ) - 2)) / B ^ 3 := by
      intro a
      rw [hB, hm]
      exact fall3_eq E a (ne_of_gt hB0)
    rw [Finset.sum_congr rfl (fun a _ => hterm a)]
    rw [← Finset.sum_div]
    field_simp
  -- μ = B * acc E ≥ 2, j = floor μ, θ = μ - j
  set μ : ℚ := B * acc E with hμ
  have hμ2 : (2 : ℚ) ≤ μ := by
    have : 2 / B ≤ acc E := hacc
    rw [hμ]
    have := mul_le_mul_of_nonneg_left this (le_of_lt hB0)
    rw [mul_div_cancel₀ _ (ne_of_gt hB0)] at this
    linarith
  set j : ℕ := Nat.floor μ with hj
  have hj_le : (j : ℚ) ≤ μ := by
    rw [hj]
    exact Nat.floor_le (by linarith)
  have hj_lt : μ < (j : ℚ) + 1 := by
    rw [hj]
    exact Nat.lt_floor_add_one μ
  have hj2 : 2 ≤ j := by
    have h1 : (1 : ℚ) < (j : ℚ) := by linarith [hj_lt, hμ2]
    have h1' : 1 < j := by exact_mod_cast h1
    omega
  have hj1 : 1 ≤ j := by omega
  set θ : ℚ := μ - (j : ℚ) with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith
  -- subgradient sum
  have hsub : ∀ a : α, (m a : ℚ) * ((m a : ℚ) - 1) * ((m a : ℚ) - 2) ≥
      (j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2) +
        ((m a : ℚ) - (j : ℚ)) * (3 * (j : ℚ) * ((j : ℚ) - 1)) := by
    intro a
    have := fall3_subgrad (m a) j hj1
    have hdiff : ((j : ℚ) + 1) * ((j : ℚ) + 1 - 1) * ((j : ℚ) + 1 - 2) -
        (j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2) = 3 * (j : ℚ) * ((j : ℚ) - 1) := by ring
    rw [hdiff] at this
    exact this
  have hsum_ge : (∑ a : α, (m a : ℚ) * ((m a : ℚ) - 1) * ((m a : ℚ) - 2)) ≥
      n * ((j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2) +
        θ * (3 * (j : ℚ) * ((j : ℚ) - 1))) := by
    calc (∑ a : α, (m a : ℚ) * ((m a : ℚ) - 1) * ((m a : ℚ) - 2))
        ≥ ∑ a : α, ((j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2) +
            ((m a : ℚ) - (j : ℚ)) * (3 * (j : ℚ) * ((j : ℚ) - 1))) :=
          Finset.sum_le_sum (fun a _ => hsub a)
      _ = n * ((j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2)) +
            (∑ a : α, ((m a : ℚ) - (j : ℚ))) * (3 * (j : ℚ) * ((j : ℚ) - 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
      _ = n * ((j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2) +
            θ * (3 * (j : ℚ) * ((j : ℚ) - 1))) := by
          have hsumθ : (∑ a : α, ((m a : ℚ) - (j : ℚ))) = n * θ := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn,
              hsum_m, hθ, hμ]
            ring
          rw [hsumθ]
          ring
  -- chord: f(μ) ≤ f(j) + θ (f(j+1) - f(j))
  have hchord : μ * (μ - 1) * (μ - 2) ≤
      (j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2) +
        θ * (3 * (j : ℚ) * ((j : ℚ) - 1)) := by
    have hc := fall3_chord j hj1 θ hθ0 hθ1
    have hμeq : μ = (j : ℚ) + θ := by rw [hθ]; ring
    rw [hμeq]
    have hconv : (j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2) + θ * (3 * (j : ℚ) * ((j : ℚ) - 1)) =
        (1 - θ) * ((j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2)) +
          θ * (((j : ℚ) + 1) * ((j : ℚ) + 1 - 1) * ((j : ℚ) + 1 - 2)) := by ring
    rw [hconv]
    exact hc
  -- combine
  have hfinal : (∑ a : α, (m a : ℚ) * ((m a : ℚ) - 1) * ((m a : ℚ) - 2)) ≥
      n * (μ * (μ - 1) * (μ - 2)) := by
    have h1 := hsum_ge
    have h2 : n * ((j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2) +
        θ * (3 * (j : ℚ) * ((j : ℚ) - 1))) ≥ n * (μ * (μ - 1) * (μ - 2)) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hn0)
      exact hchord
    linarith
  rw [hfrk]
  have hpos : (0 : ℚ) < n * B ^ 3 := mul_pos hn0 (pow_pos hB0 3)
  rw [ge_iff_le, le_div_iff₀ hpos]
  have hμeq : μ * (μ - 1) * (μ - 2) = B ^ 3 * (acc E * (acc E - 1 / B) * (acc E - 2 / B)) := by
    rw [hμ]
    field_simp
  nlinarith [hfinal, hμeq]

end KForking
end Extraction

end ECDLPForking
