import Mathlib
/-! # T-2396: Bellare-Neven GFL, k-Forking, Schnorr/Okamoto & G6-Orbit GGM Composition -/
open Finset
namespace GeneralForkingECDLP
/-- Exact finite variance identity over `ℚ`:
`∑ i, (f i - μ)^2 = ∑ i, (f i)^2 - |ι| * μ^2` when `∑ i, f i = |ι| * μ`. -/
lemma sum_sq_sub_const {ι : Type*} [Fintype ι] (f : ι → ℚ) (μ : ℚ)
    (hsum : ∑ i : ι, f i = (Fintype.card ι : ℚ) * μ) :
    ∑ i : ι, (f i - μ) ^ 2 = (∑ i : ι, (f i) ^ 2) - (Fintype.card ι : ℚ) * μ ^ 2 := by
  have ht : ∀ i : ι, (f i - μ) ^ 2 = (f i) ^ 2 - 2 * μ * f i + μ ^ 2 := fun _ => by ring
  simp_rw [ht, sum_add_distrib, sum_sub_distrib, ← mul_sum,
           sum_const, card_univ, nsmul_eq_mul, hsum]
  ring
/-! ## Pillar 1: Combinatorial Forking, Row-Variance Identity & Splitting Lemma -/
section Pillar1
def rowCount {α β : Type*} [Fintype β] (E : α → β → Bool) (a : α) : ℕ :=
  (univ.filter (fun b => E a b = true)).card
noncomputable def rowProb {α β : Type*} [Fintype β] (E : α → β → Bool) (a : α) : ℚ :=
  (rowCount E a : ℚ) / (Fintype.card β : ℚ)
def accCount {α β : Type*} [Fintype α] [Fintype β] (E : α → β → Bool) : ℕ :=
  (univ.filter (fun p : α × β => E p.1 p.2 = true)).card
noncomputable def acc {α β : Type*} [Fintype α] [Fintype β] (E : α → β → Bool) : ℚ :=
  (accCount E : ℚ) / ((Fintype.card α : ℚ) * (Fintype.card β : ℚ))
def forkPairs {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (E : α → β → Bool) : ℕ :=
  (univ.filter (fun t : α × β × β =>
    E t.1 t.2.1 = true ∧ E t.1 t.2.2 = true ∧ t.2.1 ≠ t.2.2)).card
noncomputable def frk {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (E : α → β → Bool) : ℚ :=
  (forkPairs E : ℚ) / ((Fintype.card α : ℚ) * (Fintype.card β : ℚ) ^ 2)
noncomputable def rowVar {α β : Type*} [Fintype α] [Fintype β] (E : α → β → Bool) : ℚ :=
  (∑ a : α, (rowProb E a - acc E) ^ 2) / (Fintype.card α : ℚ)
lemma rowProb_nonneg {α β : Type*} [Fintype β] (E : α → β → Bool) (a : α) :
    0 ≤ rowProb E a := by unfold rowProb; positivity
lemma rowProb_le_one {α β : Type*} [Fintype β] (E : α → β → Bool) (a : α)
    (hβ : 0 < Fintype.card β) : rowProb E a ≤ 1 := by
  unfold rowProb rowCount
  have hβq : (0 : ℚ) < (Fintype.card β : ℚ) := by exact_mod_cast hβ
  exact (div_le_one hβq).mpr (by exact_mod_cast card_filter_le (univ : Finset β) _)
lemma acc_eq_avg_rowProb {α β : Type*} [Fintype α] [Fintype β] (E : α → β → Bool) :
    acc E = (∑ a : α, rowProb E a) / (Fintype.card α : ℚ) := by
  have hc : accCount E = ∑ a : α, rowCount E a := by
    unfold accCount rowCount
    rw [card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => (card_filter _ _).symm
  unfold acc rowProb
  rw [hc, Nat.cast_sum, ← sum_div, div_div, mul_comm]
lemma acc_nonneg {α β : Type*} [Fintype α] [Fintype β] (E : α → β → Bool) :
    0 ≤ acc E := by unfold acc; positivity
lemma forkPairs_eq_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (E : α → β → Bool) :
    (forkPairs E : ℚ) = ∑ a : α, (rowCount E a : ℚ) * ((rowCount E a : ℚ) - 1) := by
  have hnat : forkPairs E = ∑ a : α, rowCount E a * (rowCount E a - 1) := by
    unfold forkPairs rowCount
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    set S := univ.filter (fun b : β => E a b = true)
    have hinner : ∀ b1 : β,
        (∑ b2 : β, if E a b1 = true ∧ E a b2 = true ∧ b1 ≠ b2 then 1 else 0) =
          if b1 ∈ S then S.card - 1 else 0 := by
      intro b1
      by_cases hb1 : E a b1 = true
      · have hmem : b1 ∈ S := by simp [S, hb1]
        rw [if_pos hmem, ← card_erase_of_mem hmem, card_eq_sum_ones]
        have heq : S.erase b1 = univ.filter (fun b2 : β => E a b1 = true ∧ E a b2 = true ∧ b1 ≠ b2) := by
          ext b2; simp [S, hb1, ne_comm, and_comm]
        rw [heq, sum_filter]
      · simp [S, hb1]
    simp_rw [hinner]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter,
        sum_const, smul_eq_mul]
  rw [hnat, Nat.cast_sum]
  refine sum_congr rfl fun a _ => ?_
  cases h : rowCount E a with
  | zero => simp
  | succ m => push_cast; ring
lemma frk_eq_avg_row {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (E : α → β → Bool) (hβ : (Fintype.card β : ℚ) ≠ 0) :
    frk E = (∑ a : α, ((rowProb E a) ^ 2 - rowProb E a / (Fintype.card β : ℚ))) /
      (Fintype.card α : ℚ) := by
  unfold frk
  rw [forkPairs_eq_sum]
  have ht : ∀ a : α, (rowCount E a : ℚ) * ((rowCount E a : ℚ) - 1) =
      ((rowProb E a) ^ 2 - rowProb E a / (Fintype.card β : ℚ)) * (Fintype.card β : ℚ) ^ 2 := by
    intro a; unfold rowProb; field_simp
  simp_rw [ht]
  rw [← sum_mul, mul_div_mul_right _ _ (pow_ne_zero 2 hβ)]
/-- **Pillar 1**: Exact finite row-variance forking identity. -/
theorem frk_eq_row_variance {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (E : α → β → Bool) (hα : (Fintype.card α : ℚ) ≠ 0) (hβ : (Fintype.card β : ℚ) ≠ 0) :
    frk E = acc E * (acc E - 1 / (Fintype.card β : ℚ)) + rowVar E := by
  have hsum : ∑ a : α, rowProb E a = (Fintype.card α : ℚ) * acc E := by
    rw [acc_eq_avg_rowProb]; field_simp
  rw [frk_eq_avg_row E hβ, rowVar, sum_sq_sub_const (rowProb E) (acc E) hsum,
      sum_sub_distrib, ← sum_div, hsum]
  field_simp; ring
lemma rowVar_nonneg {α β : Type*} [Fintype α] [Fintype β] (E : α → β → Bool) :
    0 ≤ rowVar E :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
/-- **Pillar 1**: Single-query forking lower bound `acc E * (acc E - 1/|β|) ≤ frk E`. -/
theorem frk_ge_acc_bound {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (E : α → β → Bool) (hα : (Fintype.card α : ℚ) ≠ 0) (hβ : (Fintype.card β : ℚ) ≠ 0) :
    acc E * (acc E - 1 / (Fintype.card β : ℚ)) ≤ frk E := by
  rw [frk_eq_row_variance E hα hβ]; linarith [rowVar_nonneg E]
/-- **Pillar 1**: Equality in the forking bound holds iff every row has probability `acc E`. -/
theorem frk_eq_acc_bound_iff {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (E : α → β → Bool) (hα : 0 < Fintype.card α) (hβ : (Fintype.card β : ℚ) ≠ 0) :
    frk E = acc E * (acc E - 1 / (Fintype.card β : ℚ)) ↔ ∀ a : α, rowProb E a = acc E := by
  have hα0 : (0 : ℚ) < (Fintype.card α : ℚ) := by exact_mod_cast hα
  rw [frk_eq_row_variance E (ne_of_gt hα0) hβ]
  constructor
  · intro heq a
    have hvar0 : rowVar E = 0 := by linarith
    have hsum0 : ∑ x : α, (rowProb E x - acc E) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hvar0).resolve_right (ne_of_gt hα0)
    have hsq0 := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 a (mem_univ a)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · intro hall
    have hvar0 : rowVar E = 0 := by
      unfold rowVar
      rw [sum_eq_zero fun a _ => by rw [hall a, sub_self, zero_pow two_ne_zero], zero_div]
    linarith
/-- **Pillar 1**: General heavy-row splitting lemma for any threshold `t < 1`. -/
theorem splitting_lemma_general {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Bool) (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (t : ℚ) (ht : t < 1) :
    (acc E - t) / (1 - t) ≤
      ((univ.filter (fun a => t ≤ rowProb E a)).card : ℚ) / (Fintype.card α : ℚ) := by
  have hαq : (0 : ℚ) < (Fintype.card α : ℚ) := by exact_mod_cast hα
  set H := univ.filter (fun a => t ≤ rowProb E a)
  set Hc := univ.filter (fun a => ¬ (t ≤ rowProb E a))
  have hsum : ∑ a : α, rowProb E a = (Fintype.card α : ℚ) * acc E := by
    rw [acc_eq_avg_rowProb]; field_simp
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset α) (fun a => t ≤ rowProb E a) (rowProb E)
  have hHle : ∑ a ∈ H, rowProb E a ≤ (H.card : ℚ) :=
    le_trans (sum_le_sum fun a _ => rowProb_le_one E a hβ) (by simp)
  have hcard : (Hc.card : ℚ) = (Fintype.card α : ℚ) - (H.card : ℚ) := by
    have hnat := card_filter_add_card_filter_not (s := (univ : Finset α)) (p := fun a => t ≤ rowProb E a)
    rw [card_univ] at hnat
    have hq : (H.card : ℚ) + (Hc.card : ℚ) = (Fintype.card α : ℚ) := by exact_mod_cast hnat
    linarith
  have hHcle : ∑ a ∈ Hc, rowProb E a ≤ ((Fintype.card α : ℚ) - (H.card : ℚ)) * t := by
    calc ∑ a ∈ Hc, rowProb E a ≤ ∑ _a ∈ Hc, t := sum_le_sum fun a ha => by
            simp only [Hc, mem_filter, mem_univ, true_and] at ha; exact le_of_lt (lt_of_not_ge ha)
      _ = (Hc.card : ℚ) * t := by rw [sum_const, nsmul_eq_mul]
      _ = ((Fintype.card α : ℚ) - (H.card : ℚ)) * t := by rw [hcard]
  rw [div_le_div_iff₀ (sub_pos.mpr ht) hαq]
  nlinarith
/-- **Pillar 1**: Sharp Pointcheval-Stern heavy-row splitting lemma at `t = acc E / 2`. -/
theorem splitting_lemma_sharp {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Bool) (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (hacc1 : acc E ≤ 1) :
    acc E / (2 - acc E) ≤
      ((univ.filter (fun a => acc E / 2 ≤ rowProb E a)).card : ℚ) / (Fintype.card α : ℚ) := by
  have h := splitting_lemma_general E hα hβ (acc E / 2) (by linarith)
  have heq : (acc E - acc E / 2) / (1 - acc E / 2) = acc E / (2 - acc E) := by
    have h1 : (2 : ℚ) - acc E ≠ 0 := by linarith
    have h2 : (1 : ℚ) - acc E / 2 ≠ 0 := by linarith
    field_simp; ring
  rwa [heq] at h
/-- **Pillar 1**: Equality in the sharp splitting lemma holds iff `acc E = 1`. -/
theorem splitting_equality_iff {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Bool) (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (hacc0 : 0 < acc E) (hacc1 : acc E ≤ 1) :
    ((univ.filter (fun a => acc E / 2 ≤ rowProb E a)).card : ℚ) / (Fintype.card α : ℚ) =
        acc E / (2 - acc E) ↔ acc E = 1 := by
  have hαq : (0 : ℚ) < (Fintype.card α : ℚ) := by exact_mod_cast hα
  have h2a : (0 : ℚ) < 2 - acc E := by linarith
  set H := univ.filter (fun a => acc E / 2 ≤ rowProb E a)
  set Hc := univ.filter (fun a => ¬ (acc E / 2 ≤ rowProb E a))
  have hsum : ∑ a : α, rowProb E a = (Fintype.card α : ℚ) * acc E := by
    rw [acc_eq_avg_rowProb]; field_simp
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset α)
    (fun a => acc E / 2 ≤ rowProb E a) (rowProb E)
  have hHle : ∑ a ∈ H, rowProb E a ≤ (H.card : ℚ) :=
    le_trans (sum_le_sum fun a _ => rowProb_le_one E a hβ) (by simp)
  have hcard : (Hc.card : ℚ) = (Fintype.card α : ℚ) - (H.card : ℚ) := by
    have hnat := card_filter_add_card_filter_not (s := (univ : Finset α))
      (p := fun a => acc E / 2 ≤ rowProb E a)
    rw [card_univ] at hnat
    have hq : (H.card : ℚ) + (Hc.card : ℚ) = (Fintype.card α : ℚ) := by exact_mod_cast hnat
    linarith
  constructor
  · intro heq
    have hHval : (H.card : ℚ) = (Fintype.card α : ℚ) * acc E / (2 - acc E) := by
      rw [div_eq_div_iff (ne_of_gt hαq) (ne_of_gt h2a)] at heq
      rw [eq_div_iff (ne_of_gt h2a)]; linarith
    have htight : (Fintype.card α : ℚ) * acc E =
        (H.card : ℚ) + ((Fintype.card α : ℚ) - (H.card : ℚ)) * (acc E / 2) := by
      rw [hHval]; field_simp; ring
    have hHc_empty : Hc = ∅ := by
      by_contra hne
      obtain ⟨a0, ha0⟩ := nonempty_iff_ne_empty.mpr hne
      have hlt : ∑ a ∈ Hc, rowProb E a < (Hc.card : ℚ) * (acc E / 2) := by
        calc ∑ a ∈ Hc, rowProb E a < ∑ _a ∈ Hc, (acc E / 2) :=
              sum_lt_sum (fun a ha => by
                simp only [Hc, mem_filter, mem_univ, true_and] at ha; exact le_of_lt (lt_of_not_ge ha))
                ⟨a0, ha0, by simp only [Hc, mem_filter, mem_univ, true_and] at ha0; exact lt_of_not_ge ha0⟩
          _ = (Hc.card : ℚ) * (acc E / 2) := by rw [sum_const, nsmul_eq_mul]
      rw [hcard] at hlt; linarith
    have hHfull : (H.card : ℚ) = (Fintype.card α : ℚ) := by simp [hHc_empty] at hcard; linarith
    rw [hHfull] at hHval
    have hne : (Fintype.card α : ℚ) ≠ 0 := ne_of_gt hαq
    field_simp at hHval; linarith
  · intro h1
    have hall : ∀ a : α, rowProb E a = 1 := by
      intro a; by_contra hne
      have hstrict : ∑ c : α, rowProb E c < ∑ _c : α, (1 : ℚ) :=
        sum_lt_sum (fun c _ => rowProb_le_one E c hβ)
          ⟨a, mem_univ a, lt_of_le_of_ne (rowProb_le_one E a hβ) hne⟩
      simp at hstrict; rw [hsum, h1, mul_one] at hstrict; linarith
    have hHuniv : H = univ := filter_true_of_mem fun a _ => by rw [hall a, h1]; norm_num
    change (H.card : ℚ) / (Fintype.card α : ℚ) = acc E / (2 - acc E)
    rw [hHuniv, card_univ, h1, div_self (ne_of_gt hαq)]; norm_num
end Pillar1
/-! ## Pillar 2: Bellare-Neven (2006) h-Query General Forking Lemma, Double-Variance & Sharpness -/
section Pillar2
abbrev OPre (h : ℕ) (β : Type*) (j : Fin h) := { i : Fin h // i < j } → β
abbrev OSuf (h : ℕ) (β : Type*) (j : Fin h) := { i : Fin h // j < i } → β
def combO {h : ℕ} {β : Type*} (j : Fin h)
    (pre : OPre h β j) (b : β) (suf : OSuf h β j) : Fin h → β :=
  fun i => if hlt : i < j then pre ⟨i, hlt⟩ else if hgt : j < i then suf ⟨i, hgt⟩ else b
def combEq {h : ℕ} {β : Type*} (j : Fin h) :
    OPre h β j × β × OSuf h β j ≃ (Fin h → β) where
  toFun := fun ⟨pre, b, suf⟩ => combO j pre b suf
  invFun := fun H => (fun ⟨i, _⟩ => H i, H j, fun ⟨i, _⟩ => H i)
  left_inv := by
    rintro ⟨pre, b, suf⟩
    refine Prod.ext (funext fun ⟨i, hlt⟩ => by simp [combO, hlt])
      (Prod.ext (by simp [combO]) (funext fun ⟨i, hgt⟩ => by
        simp [combO, not_lt_of_gt hgt, hgt]))
  right_inv := by
    intro H; funext i
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [combO, hlt]
    · simp [combO]
    · simp [combO, not_lt_of_gt hgt, hgt]
noncomputable def cProb {h : ℕ} {Ω β : Type*} [Fintype β]
    (A : Ω → (Fin h → β) → Option (Fin h)) (j : Fin h)
    (ρ : Ω) (pre : OPre h β j) (b : β) : ℚ :=
  ((univ.filter (fun suf : OSuf h β j =>
    A ρ (combO j pre b suf) = some j)).card : ℚ) /
    (Fintype.card (OSuf h β j) : ℚ)
noncomputable def rMean {h : ℕ} {Ω β : Type*} [Fintype β]
    (A : Ω → (Fin h → β) → Option (Fin h)) (j : Fin h)
    (ρ : Ω) (pre : OPre h β j) : ℚ :=
  (∑ b : β, cProb A j ρ pre b) / (Fintype.card β : ℚ)
noncomputable def accIdx {h : ℕ} {Ω β : Type*} [Fintype Ω] [Fintype β]
    (A : Ω → (Fin h → β) → Option (Fin h)) (j : Fin h) : ℚ :=
  ((univ.filter (fun p : Ω × (Fin h → β) => A p.1 p.2 = some j)).card : ℚ) /
    ((Fintype.card Ω : ℚ) * (Fintype.card (Fin h → β) : ℚ))
noncomputable def accBN {h : ℕ} {Ω β : Type*} [Fintype Ω] [Fintype β]
    (A : Ω → (Fin h → β) → Option (Fin h)) : ℚ := ∑ j : Fin h, accIdx A j
noncomputable def frkIdx {h : ℕ} {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (A : Ω → (Fin h → β) → Option (Fin h)) (j : Fin h) : ℚ :=
  (∑ p : Ω × OPre h β j,
    (∑ b1 : β, ∑ b2 : β,
      if b1 ≠ b2 then cProb A j p.1 p.2 b1 * cProb A j p.1 p.2 b2 else 0) /
      (Fintype.card β : ℚ) ^ 2) /
    (Fintype.card (Ω × OPre h β j) : ℚ)
noncomputable def frkBN {h : ℕ} {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (A : Ω → (Fin h → β) → Option (Fin h)) : ℚ := ∑ j : Fin h, frkIdx A j
noncomputable def idxVarBN {h : ℕ} {Ω β : Type*} [Fintype Ω] [Fintype β]
    (A : Ω → (Fin h → β) → Option (Fin h)) : ℚ :=
  ∑ j : Fin h, (accIdx A j - accBN A / (h : ℚ)) ^ 2
noncomputable def rowVarIdxBN {h : ℕ} {Ω β : Type*} [Fintype Ω] [Fintype β]
    (A : Ω → (Fin h → β) → Option (Fin h)) (j : Fin h) : ℚ :=
  (∑ p : Ω × OPre h β j, (rMean A j p.1 p.2 - accIdx A j) ^ 2) /
    (Fintype.card (Ω × OPre h β j) : ℚ)
noncomputable def rowVarBN {h : ℕ} {Ω β : Type*} [Fintype Ω] [Fintype β]
    (A : Ω → (Fin h → β) → Option (Fin h)) : ℚ := ∑ j : Fin h, rowVarIdxBN A j
noncomputable def slackIdxBN {h : ℕ} {Ω β : Type*} [Fintype Ω] [Fintype β]
    (A : Ω → (Fin h → β) → Option (Fin h)) (j : Fin h) : ℚ :=
  (∑ p : Ω × OPre h β j,
    (∑ b : β, cProb A j p.1 p.2 b * (1 - cProb A j p.1 p.2 b)) /
      (Fintype.card β : ℚ) ^ 2) /
    (Fintype.card (Ω × OPre h β j) : ℚ)
noncomputable def slackBN {h : ℕ} {Ω β : Type*} [Fintype Ω] [Fintype β]
    (A : Ω → (Fin h → β) → Option (Fin h)) : ℚ := ∑ j : Fin h, slackIdxBN A j
lemma cProb_le_one {h : ℕ} {Ω β : Type*} [Fintype β]
    (A : Ω → (Fin h → β) → Option (Fin h)) (j : Fin h)
    (ρ : Ω) (pre : OPre h β j) (b : β) (hβ : 0 < Fintype.card β) :
    cProb A j ρ pre b ≤ 1 := by
  unfold cProb
  have hs : 0 < Fintype.card (OSuf h β j) := by
    rw [Fintype.card_fun]; exact pow_pos hβ _
  exact (div_le_one (by exact_mod_cast hs)).mpr (by exact_mod_cast card_filter_le _ _)
lemma accIdx_eq_avg_rowMean {h : ℕ} {Ω β : Type*} [Fintype Ω] [Fintype β]
    (A : Ω → (Fin h → β) → Option (Fin h)) (j : Fin h)
    (hΩ : 0 < Fintype.card Ω) (hβ : 0 < Fintype.card β) :
    accIdx A j =
      (∑ p : Ω × OPre h β j, rMean A j p.1 p.2) /
        (Fintype.card (Ω × OPre h β j) : ℚ) := by
  have hcard : (Fintype.card (Fin h → β) : ℚ) =
      (Fintype.card (OPre h β j) : ℚ) * (Fintype.card β : ℚ) *
        (Fintype.card (OSuf h β j) : ℚ) := by
    have hnat : Fintype.card (Fin h → β) =
        Fintype.card (OPre h β j) * (Fintype.card β * Fintype.card (OSuf h β j)) := by
      rw [← Fintype.card_congr (combEq j), Fintype.card_prod, Fintype.card_prod]
    rw [hnat]; push_cast; ring
  have hcnt : ((univ.filter (fun p : Ω × (Fin h → β) => A p.1 p.2 = some j)).card : ℚ) =
      ∑ p : Ω × OPre h β j, ∑ b : β,
        ((univ.filter (fun suf : OSuf h β j =>
          A p.1 (combO j p.2 b suf) = some j)).card : ℚ) := by
    have hnat : (univ.filter (fun p : Ω × (Fin h → β) => A p.1 p.2 = some j)).card =
        ∑ p : Ω × OPre h β j, ∑ b : β,
          (univ.filter (fun suf : OSuf h β j =>
            A p.1 (combO j p.2 b suf) = some j)).card := by
      rw [card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine sum_congr rfl fun ρ _ => ?_
      rw [← Equiv.sum_comp (combEq j), Fintype.sum_prod_type]
      refine sum_congr rfl fun pre _ => ?_
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun b _ => (card_filter _ _).symm
    rw [hnat]; push_cast; rfl
  have hpre : (Fintype.card (OPre h β j) : ℚ) ≠ 0 := by
    have : 0 < Fintype.card (OPre h β j) := by rw [Fintype.card_fun]; exact pow_pos hβ _
    exact_mod_cast ne_of_gt this
  have hsuf : (Fintype.card (OSuf h β j) : ℚ) ≠ 0 := by
    have : 0 < Fintype.card (OSuf h β j) := by rw [Fintype.card_fun]; exact pow_pos hβ _
    exact_mod_cast ne_of_gt this
  have hΩq : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hΩ
  have hβq : (Fintype.card β : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hβ
  unfold accIdx rMean cProb
  rw [hcnt, hcard, Fintype.card_prod, Nat.cast_mul]
  simp_rw [← sum_div]
  field_simp
lemma frkIdx_decomp {h : ℕ} {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (A : Ω → (Fin h → β) → Option (Fin h)) (j : Fin h)
    (hΩ : 0 < Fintype.card Ω) (hβ : 0 < Fintype.card β) :
    frkIdx A j =
      accIdx A j * (accIdx A j - 1 / (Fintype.card β : ℚ)) +
        rowVarIdxBN A j + slackIdxBN A j := by
  have hpre : 0 < Fintype.card (OPre h β j) := by
    rw [Fintype.card_fun]; exact pow_pos hβ _
  have hN : (Fintype.card (Ω × OPre h β j) : ℚ) ≠ 0 := by
    rw [Fintype.card_prod]; exact_mod_cast ne_of_gt (Nat.mul_pos hΩ hpre)
  have hB : (Fintype.card β : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hβ
  have hcell : ∀ p : Ω × OPre h β j,
      (∑ b1 : β, ∑ b2 : β,
        if b1 ≠ b2 then cProb A j p.1 p.2 b1 * cProb A j p.1 p.2 b2 else 0) /
        (Fintype.card β : ℚ) ^ 2 =
      (rMean A j p.1 p.2) ^ 2 - rMean A j p.1 p.2 / (Fintype.card β : ℚ) +
        (∑ b : β, cProb A j p.1 p.2 b * (1 - cProb A j p.1 p.2 b)) /
          (Fintype.card β : ℚ) ^ 2 := by
    intro p
    have hdiag : (∑ b1 : β, ∑ b2 : β,
        if b1 ≠ b2 then cProb A j p.1 p.2 b1 * cProb A j p.1 p.2 b2 else 0) =
        (∑ b : β, cProb A j p.1 p.2 b) ^ 2 - ∑ b : β, (cProb A j p.1 p.2 b) ^ 2 := by
      have hsq : (∑ b : β, cProb A j p.1 p.2 b) ^ 2 =
          ∑ b1 : β, ∑ b2 : β, cProb A j p.1 p.2 b1 * cProb A j p.1 p.2 b2 := by
        rw [sq, sum_mul_sum]
      have hsp : ∑ b1 : β, ∑ b2 : β, cProb A j p.1 p.2 b1 * cProb A j p.1 p.2 b2 =
          (∑ b1 : β, ∑ b2 : β,
            if b1 ≠ b2 then cProb A j p.1 p.2 b1 * cProb A j p.1 p.2 b2 else 0) +
          ∑ b : β, (cProb A j p.1 p.2 b) ^ 2 := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun b1 _ => ?_
        have h1 : ∑ b2 : β, cProb A j p.1 p.2 b1 * cProb A j p.1 p.2 b2 =
            (∑ b2 : β, if b1 ≠ b2 then cProb A j p.1 p.2 b1 * cProb A j p.1 p.2 b2 else 0) +
            (∑ b2 : β, if b1 = b2 then cProb A j p.1 p.2 b1 * cProb A j p.1 p.2 b2 else 0) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun b2 _ => by by_cases h12 : b1 = b2 <;> simp [h12]
        rw [h1]; congr 1; simp [sq]
      linarith
    have hsl : ∑ b : β, cProb A j p.1 p.2 b * (1 - cProb A j p.1 p.2 b) =
        (∑ b : β, cProb A j p.1 p.2 b) - ∑ b : β, (cProb A j p.1 p.2 b) ^ 2 := by
      have ht : ∀ b : β, cProb A j p.1 p.2 b * (1 - cProb A j p.1 p.2 b) =
          cProb A j p.1 p.2 b - (cProb A j p.1 p.2 b) ^ 2 := fun _ => by ring
      simp_rw [ht, sum_sub_distrib]
    rw [hdiag, hsl]; unfold rMean; field_simp; ring
  have hsum : ∑ p : Ω × OPre h β j, rMean A j p.1 p.2 =
      (Fintype.card (Ω × OPre h β j) : ℚ) * accIdx A j := by
    rw [accIdx_eq_avg_rowMean A j hΩ hβ]; field_simp
  unfold frkIdx rowVarIdxBN slackIdxBN
  simp_rw [hcell, sum_add_distrib, sum_sub_distrib, ← sum_div]
  rw [sum_sq_sub_const (fun p : Ω × OPre h β j => rMean A j p.1 p.2) (accIdx A j) hsum,
      hsum]
  field_simp; ring
/-- **Pillar 2**: Exact Bellare-Neven `h`-query double-variance (+ suffix-slack) decomposition. -/
theorem bellare_neven_double_variance {h : ℕ} {Ω β : Type*}
    [Fintype Ω] [Fintype β] [DecidableEq β]
    (A : Ω → (Fin h → β) → Option (Fin h))
    (hh : 0 < h) (hΩ : 0 < Fintype.card Ω) (hβ : 0 < Fintype.card β) :
    frkBN A =
      accBN A * (accBN A / (h : ℚ) - 1 / (Fintype.card β : ℚ)) +
        idxVarBN A + rowVarBN A + slackBN A := by
  have hhq : (h : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hh
  unfold frkBN rowVarBN slackBN idxVarBN
  simp_rw [frkIdx_decomp A _ hΩ hβ, sum_add_distrib]
  have hsum : ∑ j : Fin h, accIdx A j = (Fintype.card (Fin h) : ℚ) * (accBN A / (h : ℚ)) := by
    rw [Fintype.card_fin]; unfold accBN; field_simp
  have hsq := sum_sq_sub_const (accIdx A) (accBN A / (h : ℚ)) hsum
  rw [Fintype.card_fin] at hsq
  have hlhs : ∑ j : Fin h, accIdx A j * (accIdx A j - 1 / (Fintype.card β : ℚ)) =
      (∑ j : Fin h, (accIdx A j) ^ 2) - accBN A / (Fintype.card β : ℚ) := by
    have ht : ∀ j : Fin h, accIdx A j * (accIdx A j - 1 / (Fintype.card β : ℚ)) =
        (accIdx A j) ^ 2 - accIdx A j / (Fintype.card β : ℚ) := fun _ => by ring
    simp_rw [ht, sum_sub_distrib, ← sum_div]; rfl
  rw [hsq, hlhs]; field_simp; ring
/-- **Pillar 2**: Bellare-Neven (2006) `h`-query General Forking Lemma. -/
theorem bellare_neven_gfl {h : ℕ} {Ω β : Type*}
    [Fintype Ω] [Fintype β] [DecidableEq β]
    (A : Ω → (Fin h → β) → Option (Fin h))
    (hh : 0 < h) (hΩ : 0 < Fintype.card Ω) (hβ : 0 < Fintype.card β) :
    accBN A * (accBN A / (h : ℚ) - 1 / (Fintype.card β : ℚ)) ≤ frkBN A := by
  rw [bellare_neven_double_variance A hh hΩ hβ]
  have h1 : 0 ≤ idxVarBN A := sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ rowVarBN A := sum_nonneg fun _ _ =>
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have h3 : 0 ≤ slackBN A := sum_nonneg fun j _ =>
    div_nonneg (sum_nonneg fun p _ => div_nonneg (sum_nonneg fun b _ =>
      mul_nonneg (by unfold cProb; positivity)
        (sub_nonneg.mpr (cProb_le_one A j p.1 p.2 b hβ))) (sq_nonneg _)) (Nat.cast_nonneg _)
  linarith
noncomputable def accH {h : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (E : Fin h → α → β → Bool) : ℚ := ∑ j : Fin h, acc (E j)
noncomputable def frkH {h : ℕ} {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (E : Fin h → α → β → Bool) : ℚ := ∑ j : Fin h, frk (E j)
noncomputable def indexVarH {h : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (E : Fin h → α → β → Bool) : ℚ := ∑ j : Fin h, (acc (E j) - accH E / (h : ℚ)) ^ 2
noncomputable def rowVarH {h : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (E : Fin h → α → β → Bool) : ℚ := ∑ j : Fin h, rowVar (E j)
/-- **Pillar 2**: Exact double-variance decomposition for `h`-query families. -/
theorem frkH_double_variance {h : ℕ} {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (E : Fin h → α → β → Bool) (hh : 0 < h)
    (hα : (Fintype.card α : ℚ) ≠ 0) (hβ : (Fintype.card β : ℚ) ≠ 0) :
    frkH E = accH E * (accH E / (h : ℚ) - 1 / (Fintype.card β : ℚ)) +
      indexVarH E + rowVarH E := by
  have hhq : (h : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hh
  unfold frkH rowVarH indexVarH
  simp_rw [frk_eq_row_variance _ hα hβ, sum_add_distrib]
  have hsum : ∑ j : Fin h, acc (E j) = (Fintype.card (Fin h) : ℚ) * (accH E / (h : ℚ)) := by
    rw [Fintype.card_fin]; unfold accH; field_simp
  have hsq := sum_sq_sub_const (fun j => acc (E j)) (accH E / (h : ℚ)) hsum
  rw [Fintype.card_fin] at hsq
  have hlhs : ∑ j : Fin h, acc (E j) * (acc (E j) - 1 / (Fintype.card β : ℚ)) =
      (∑ j : Fin h, (acc (E j)) ^ 2) - accH E / (Fintype.card β : ℚ) := by
    have ht : ∀ j : Fin h, acc (E j) * (acc (E j) - 1 / (Fintype.card β : ℚ)) =
        (acc (E j)) ^ 2 - acc (E j) / (Fintype.card β : ℚ) := fun _ => by ring
    simp_rw [ht, sum_sub_distrib, ← sum_div]; rfl
  rw [hsq, hlhs]; field_simp; ring
/-- Constructive sharpness witness on `β = Fin (h * m)` with pairwise-disjoint slices `[j*m, j*m+k)`. -/
def sharpWitness (h m k : ℕ) : Fin h → Unit → Fin (h * m) → Bool :=
  fun j _ b => decide (j.val * m ≤ b.val ∧ b.val < j.val * m + k)
/-- The `h` slices of `sharpWitness h m k` are pairwise disjoint for `k ≤ m`. -/
theorem sharpWitness_disjoint {h m k : ℕ} (hk : k ≤ m)
    {j1 j2 : Fin h} {b : Fin (h * m)}
    (h1 : sharpWitness h m k j1 () b = true) (h2 : sharpWitness h m k j2 () b = true) :
    j1 = j2 := by
  simp only [sharpWitness, decide_eq_true_eq] at h1 h2
  ext; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : j1.val * m + m ≤ j2.val * m := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right m hlt
    omega
  · have : j2.val * m + m ≤ j1.val * m := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right m hgt
    omega
lemma sharpWitness_rowCount {h m k : ℕ} (hk : k ≤ m) (j : Fin h) :
    rowCount (sharpWitness h m k j) () = k := by
  unfold rowCount sharpWitness
  have hc : (univ.filter (fun b : Fin (h * m) =>
      decide (j.val * m ≤ b.val ∧ b.val < j.val * m + k) = true)).card = (range k).card := by
    refine card_bij (fun b _ => b.val - j.val * m)
      (fun b hb => by simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at hb; simp [mem_range]; omega)
      (fun b1 hb1 b2 hb2 heq => by
        simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at hb1 hb2; ext; omega)
      (fun t ht => by
        simp only [mem_range] at ht
        have hlt : j.val * m + t < h * m := by
          have : j.val * m + m ≤ h * m := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right m j.isLt
          omega
        exact ⟨⟨j.val * m + t, hlt⟩, by simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq]; omega,
          Nat.add_sub_cancel_left _ _⟩)
  rw [hc, card_range]
/-- **Pillar 2**: Constructive sharpness witness achieving exact equality for all `h ≥ 1, m ≥ 1, k ≤ m`. -/
theorem sharpWitness_exact_equality {h m k : ℕ} (hh : 0 < h) (hm : 0 < m) (hk : k ≤ m) :
    accH (sharpWitness h m k) = (k : ℚ) / (m : ℚ) ∧
    frkH (sharpWitness h m k) =
      accH (sharpWitness h m k) *
        (accH (sharpWitness h m k) / (h : ℚ) - 1 / (Fintype.card (Fin (h * m)) : ℚ)) := by
  have hhq : (h : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hh
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hm
  have hβ : (Fintype.card (Fin (h * m)) : ℚ) ≠ 0 := by
    rw [Fintype.card_fin]; exact_mod_cast ne_of_gt (Nat.mul_pos hh hm)
  have hacc_j : ∀ j : Fin h, acc (sharpWitness h m k j) = (k : ℚ) / ((h : ℚ) * (m : ℚ)) := by
    intro j; rw [acc_eq_avg_rowProb]
    simp only [Fintype.card_unique, Nat.cast_one, div_one, univ_unique, sum_singleton]
    unfold rowProb; rw [sharpWitness_rowCount hk j, Fintype.card_fin, Nat.cast_mul]
  have haccH : accH (sharpWitness h m k) = (k : ℚ) / (m : ℚ) := by
    unfold accH; simp_rw [hacc_j]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  refine ⟨haccH, ?_⟩
  rw [frkH_double_variance (sharpWitness h m k) hh (by simp) hβ]
  have hivar : indexVarH (sharpWitness h m k) = 0 := sum_eq_zero fun j _ => by
    rw [hacc_j j, haccH]
    have : (k : ℚ) / ((h : ℚ) * (m : ℚ)) - (k : ℚ) / (m : ℚ) / (h : ℚ) = 0 := by field_simp; ring
    rw [this, zero_pow two_ne_zero]
  have hrvar : rowVarH (sharpWitness h m k) = 0 := sum_eq_zero fun j _ => by
    unfold rowVar
    simp only [Fintype.card_unique, Nat.cast_one, div_one, univ_unique, sum_singleton]
    have hp : rowProb (sharpWitness h m k j) () = acc (sharpWitness h m k j) := by
      rw [hacc_j j]; unfold rowProb; rw [sharpWitness_rowCount hk j, Fintype.card_fin, Nat.cast_mul]
    rw [hp, sub_self, zero_pow two_ne_zero]
  rw [hivar, hrvar, add_zero, add_zero]
end Pillar2
/-! ## Pillar 3: Arbitrary-k Generalized k-Forking via Rational Falling-Factorial Convexity -/
section Pillar3
def fall (k : ℕ) (x : ℚ) : ℚ := ∏ i ∈ range k, (x - (i : ℚ))
noncomputable def frkK {α β : Type*} [Fintype α] [Fintype β] (E : α → β → Bool) (k : ℕ) : ℚ :=
  (∑ a : α, ∏ i ∈ range k, (rowProb E a - (i : ℚ) / (Fintype.card β : ℚ))) /
    (Fintype.card α : ℚ)
noncomputable def frkKH {h : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (E : Fin h → α → β → Bool) (k : ℕ) : ℚ := ∑ j : Fin h, frkK (E j) k
lemma frkK_one {α β : Type*} [Fintype α] [Fintype β] (E : α → β → Bool) :
    frkK E 1 = acc E := by
  rw [acc_eq_avg_rowProb]; unfold frkK
  congr 1; exact sum_congr rfl fun _ _ => by simp
lemma frkK_two {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (E : α → β → Bool) (hβ : (Fintype.card β : ℚ) ≠ 0) : frkK E 2 = frk E := by
  rw [frk_eq_avg_row E hβ]; unfold frkK
  congr 1; exact sum_congr rfl fun _ _ => by simp [prod_range_succ]; ring
lemma fall_nat_nonneg (k n : ℕ) : 0 ≤ fall k (n : ℚ) := by
  unfold fall
  by_cases hkn : k ≤ n
  · refine prod_nonneg fun i hi => ?_
    have : (i : ℚ) ≤ (n : ℚ) := by exact_mod_cast le_of_lt (lt_of_lt_of_le (mem_range.mp hi) hkn)
    linarith
  · rw [prod_eq_zero (mem_range.mpr (lt_of_not_ge hkn)) (sub_self (n : ℚ))]
lemma fall_succ_sub (k : ℕ) (x : ℚ) :
    fall (k + 1) (x + 1) - fall (k + 1) x = ((k + 1 : ℕ) : ℚ) * fall k x := by
  unfold fall
  have h1 : ∏ i ∈ range (k + 1), (x + 1 - (i : ℚ)) =
      (x + 1) * ∏ i ∈ range k, (x - (i : ℚ)) := by
    rw [prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [mul_comm]; congr 1; exact prod_congr rfl fun _ _ => by ring
  rw [h1, prod_range_succ]; push_cast; ring
lemma fall_diff_monotone (k : ℕ) :
    Monotone (fun n : ℕ => fall k ((n + 1 : ℕ) : ℚ) - fall k (n : ℚ)) := by
  intro a b hab
  induction hab with
  | refl => exact le_refl _
  | @step m _ ih =>
    refine le_trans ih ?_
    cases k with
    | zero => simp [fall]
    | succ k' =>
      cases k' with
      | zero => simp [fall]
      | succ k'' =>
        have h1 : fall (k'' + 2) ((m + 1 : ℕ) : ℚ) - fall (k'' + 2) (m : ℚ) =
            ((k'' + 2 : ℕ) : ℚ) * fall (k'' + 1) (m : ℚ) := by
          have hc1 : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; ring
          rw [hc1]; exact fall_succ_sub (k'' + 1) (m : ℚ)
        have h2 : fall (k'' + 2) ((m + 1 + 1 : ℕ) : ℚ) - fall (k'' + 2) ((m + 1 : ℕ) : ℚ) =
            ((k'' + 2 : ℕ) : ℚ) * fall (k'' + 1) ((m + 1 : ℕ) : ℚ) := by
          have hc : ((m + 1 + 1 : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
          rw [hc]; exact fall_succ_sub (k'' + 1) ((m + 1 : ℕ) : ℚ)
        change fall (k'' + 2) ((m + 1 : ℕ) : ℚ) - fall (k'' + 2) (m : ℚ) ≤
          fall (k'' + 2) ((m + 1 + 1 : ℕ) : ℚ) - fall (k'' + 2) ((m + 1 : ℕ) : ℚ)
        rw [h1, h2]
        have hinc : 0 ≤ fall (k'' + 1) ((m + 1 : ℕ) : ℚ) - fall (k'' + 1) (m : ℚ) := by
          have hc : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; ring
          rw [hc, fall_succ_sub k'' (m : ℚ)]
          exact mul_nonneg (Nat.cast_nonneg _) (fall_nat_nonneg k'' m)
        nlinarith [Nat.cast_nonneg (α := ℚ) (k'' + 2)]
lemma discrete_convex_subgrad (f : ℕ → ℚ)
    (hmono : Monotone (fun t : ℕ => f (t + 1) - f t)) (m j : ℕ) :
    f j + ((m : ℚ) - (j : ℚ)) * (f (j + 1) - f j) ≤ f m := by
  by_cases hjm : j ≤ m
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjm
    clear hjm
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : f (j + 1) - f j ≤ f (j + t + 1) - f (j + t) := hmono (Nat.le_add_right j t)
      have hc : ((j + (t + 1) : ℕ) : ℚ) = ((j + t : ℕ) : ℚ) + 1 := by push_cast; ring
      have hstep : f (j + (t + 1)) = f (j + t + 1) := congrArg f (by omega)
      have hexp : ((((j + t : ℕ) : ℚ) + 1) - (j : ℚ)) * (f (j + 1) - f j) =
          (((j + t : ℕ) : ℚ) - (j : ℚ)) * (f (j + 1) - f j) + (f (j + 1) - f j) := by ring
      rw [hc, hexp, hstep]
      linarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt (lt_of_not_ge hjm))
    clear hjm
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : f (m + t + 1) - f (m + t) ≤ f (m + (t + 1) + 1) - f (m + (t + 1)) :=
        hmono (by omega)
      have hc : ((m + (t + 1) : ℕ) : ℚ) = ((m + t : ℕ) : ℚ) + 1 := by push_cast; ring
      have hstep : f (m + (t + 1)) = f (m + t + 1) := congrArg f (by omega)
      have hnp : (m : ℚ) - ((m + t : ℕ) : ℚ) ≤ 0 := by
        have : (m : ℚ) ≤ ((m + t : ℕ) : ℚ) := by exact_mod_cast Nat.le_add_right m t
        linarith
      have hml := mul_le_mul_of_nonpos_left h1 hnp
      have hexp : ((m : ℚ) - (((m + t : ℕ) : ℚ) + 1)) * (f (m + (t + 1) + 1) - f (m + (t + 1))) =
          ((m : ℚ) - ((m + t : ℕ) : ℚ)) * (f (m + (t + 1) + 1) - f (m + (t + 1))) -
            (f (m + (t + 1) + 1) - f (m + (t + 1))) := by ring
      rw [hc, hexp]
      linarith
/-- **Pillar 3**: Discrete subgradient inequality for `fall k` (all `k m j : ℕ`). -/
theorem fall_subgrad (k m j : ℕ) :
    fall k (j : ℚ) + ((m : ℚ) - (j : ℚ)) * (fall k ((j + 1 : ℕ) : ℚ) - fall k (j : ℚ)) ≤
      fall k (m : ℚ) :=
  discrete_convex_subgrad (fun t => fall k (t : ℚ)) (fall_diff_monotone k) m j
lemma fall_le_add_one (k : ℕ) : ∀ {x : ℚ}, (k : ℚ) - 1 ≤ x → fall k x ≤ fall k (x + 1) := by
  induction k with
  | zero => intro _ _; simp [fall]
  | succ k ih =>
    intro x hx
    have hxk : (k : ℚ) ≤ x := by push_cast at hx; linarith
    have hprev := ih (by linarith)
    have hnn : 0 ≤ fall k x := by
      unfold fall
      refine prod_nonneg fun i hi => ?_
      have : (i : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast (mem_range.mp hi : i + 1 ≤ k)
      linarith
    have hs1 : fall (k + 1) x = fall k x * (x - (k : ℚ)) := prod_range_succ _ k
    have hs2 : fall (k + 1) (x + 1) = fall k (x + 1) * (x + 1 - (k : ℚ)) := prod_range_succ _ k
    rw [hs1, hs2]
    nlinarith
/-- **Pillar 3**: Pure rational chord inequality for `fall k` (arbitrary `k : ℕ`). -/
theorem fall_chord (k : ℕ) :
    ∀ {x θ : ℚ}, (k : ℚ) - 1 ≤ x → 0 ≤ θ → θ ≤ 1 →
      fall k (x + θ) ≤ (1 - θ) * fall k x + θ * fall k (x + 1) := by
  induction k with
  | zero => intro _ _ _ _ _; simp [fall]
  | succ k ih =>
    intro x θ hx hθ0 hθ1
    have hxk : (k : ℚ) ≤ x := by push_cast at hx; linarith
    have hab : fall k x ≤ fall k (x + 1) := fall_le_add_one k (by linarith)
    have hih := ih (x := x) (θ := θ) (by linarith) hθ0 hθ1
    have hs1 : fall (k + 1) (x + θ) = fall k (x + θ) * (x + θ - (k : ℚ)) := prod_range_succ _ k
    have hs2 : fall (k + 1) x = fall k x * (x - (k : ℚ)) := prod_range_succ _ k
    have hs3 : fall (k + 1) (x + 1) = fall k (x + 1) * (x + 1 - (k : ℚ)) := prod_range_succ _ k
    rw [hs1, hs2, hs3]
    have hmul := mul_le_mul_of_nonneg_right hih (by linarith : (0 : ℚ) ≤ x + θ - (k : ℚ))
    have hgap : (1 - θ) * (fall k x * (x - (k : ℚ))) +
        θ * (fall k (x + 1) * (x + 1 - (k : ℚ))) -
        ((1 - θ) * fall k x + θ * fall k (x + 1)) * (x + θ - (k : ℚ)) =
        θ * (1 - θ) * (fall k (x + 1) - fall k x) := by ring
    have hnn : 0 ≤ θ * (1 - θ) * (fall k (x + 1) - fall k x) :=
      mul_nonneg (mul_nonneg hθ0 (by linarith)) (by linarith)
    linarith
lemma prod_sub_div_eq_fall (k : ℕ) (x B : ℚ) (hB : B ≠ 0) :
    ∏ i ∈ range k, (x - (i : ℚ) / B) = fall k (B * x) / B ^ k := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [prod_range_succ, ih]
    have hs : fall (k + 1) (B * x) = fall k (B * x) * (B * x - (k : ℚ)) := prod_range_succ _ k
    rw [hs, pow_succ]
    field_simp
/-- **Pillar 3**: Arbitrary-`k` single-query generalized `k`-forking lemma. -/
theorem frkK_ge_general {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Bool) (k : ℕ) (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (hacc : ((k : ℚ) - 1) / (Fintype.card β : ℚ) ≤ acc E) :
    ∏ i ∈ range k, (acc E - (i : ℚ) / (Fintype.card β : ℚ)) ≤ frkK E k := by
  set n : ℚ := (Fintype.card α : ℚ) with hn_def
  set B : ℚ := (Fintype.card β : ℚ) with hB_def
  have hn0 : 0 < n := by rw [hn_def]; exact_mod_cast hα
  have hB0 : 0 < B := by rw [hB_def]; exact_mod_cast hβ
  have hBk0 : 0 < B ^ k := pow_pos hB0 k
  set μ : ℚ := B * acc E with hμ_def
  have hμk : (k : ℚ) - 1 ≤ μ := by
    have h1 := mul_le_mul_of_nonneg_left hacc (le_of_lt hB0)
    rwa [mul_div_cancel₀ _ (ne_of_gt hB0)] at h1
  set j : ℕ := Nat.floor μ with hj_def
  have hj_le : (j : ℚ) ≤ μ := Nat.floor_le (mul_nonneg (le_of_lt hB0) (acc_nonneg E))
  have hj_lt : μ < (j : ℚ) + 1 := Nat.lt_floor_add_one μ
  have hjk : (k : ℚ) - 1 ≤ (j : ℚ) := by
    cases k with
    | zero => simp; linarith [Nat.cast_nonneg (α := ℚ) j]
    | succ k' =>
      have hk' : (k' : ℚ) ≤ μ := by push_cast at hμk; linarith
      have hq : (k' : ℚ) ≤ (j : ℚ) := by exact_mod_cast Nat.le_floor hk'
      push_cast; linarith
  set θ : ℚ := μ - (j : ℚ) with hθ_def
  have hsum_rc : ∑ a : α, (rowCount E a : ℚ) = n * μ := by
    have h1 : ∑ a : α, rowProb E a = n * acc E := by
      rw [acc_eq_avg_rowProb, hn_def]; field_simp
    unfold rowProb at h1; rw [← hB_def, ← sum_div] at h1
    have h2 := congrArg (· * B) h1
    simp only [div_mul_cancel₀ _ (ne_of_gt hB0)] at h2
    rw [hμ_def]; linarith
  have hsum_sub : n * ((1 - θ) * fall k (j : ℚ) + θ * fall k ((j + 1 : ℕ) : ℚ)) ≤
      ∑ a : α, fall k (rowCount E a : ℚ) := by
    have h1 := sum_le_sum fun a (_ : a ∈ univ) => fall_subgrad k (rowCount E a) j
    have h2 : ∑ a : α, (fall k (j : ℚ) +
        ((rowCount E a : ℚ) - (j : ℚ)) * (fall k ((j + 1 : ℕ) : ℚ) - fall k (j : ℚ))) =
        n * ((1 - θ) * fall k (j : ℚ) + θ * fall k ((j + 1 : ℕ) : ℚ)) := by
      rw [sum_add_distrib, ← sum_mul, sum_sub_distrib]
      simp_rw [sum_const, card_univ, nsmul_eq_mul, ← hn_def]
      rw [hsum_rc, hθ_def]
      ring
    linarith
  have hchord : fall k μ ≤ (1 - θ) * fall k (j : ℚ) + θ * fall k ((j + 1 : ℕ) : ℚ) := by
    have hc := fall_chord k (x := (j : ℚ)) (θ := θ) hjk (by rw [hθ_def]; linarith) (by rw [hθ_def]; linarith)
    have h1 : (j : ℚ) + θ = μ := by rw [hθ_def]; ring
    have h2 : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by push_cast; ring
    rwa [h1, ← h2] at hc
  have hfall_le := le_trans (mul_le_mul_of_nonneg_left hchord (le_of_lt hn0)) hsum_sub
  have hlhs : ∏ i ∈ range k, (acc E - (i : ℚ) / B) = fall k μ / B ^ k :=
    prod_sub_div_eq_fall k (acc E) B (ne_of_gt hB0)
  have hrhs : frkK E k = (∑ a : α, fall k (rowCount E a : ℚ)) / (n * B ^ k) := by
    unfold frkK
    have hp : ∀ a : α, ∏ i ∈ range k, (rowProb E a - (i : ℚ) / B) =
        fall k (rowCount E a : ℚ) / B ^ k := fun a => by
      rw [prod_sub_div_eq_fall k (rowProb E a) B (ne_of_gt hB0)]
      unfold rowProb; rw [← hB_def, mul_div_cancel₀ _ (ne_of_gt hB0)]
    simp_rw [← hB_def, hp]; rw [← sum_div, div_div, ← hn_def, mul_comm]
  rw [hlhs, hrhs, div_le_div_iff₀ hBk0 (mul_pos hn0 hBk0)]
  nlinarith
/-- **Pillar 3**: Arbitrary-`k` `h`-query generalized `k`-forking lemma. -/
theorem frkKH_ge_general {h : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (E : Fin h → α → β → Bool) (k : ℕ)
    (hh : 0 < h) (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (hacc : ((k : ℚ) - 1) / (Fintype.card β : ℚ) ≤ accH E / (h : ℚ)) :
    (h : ℚ) * ∏ i ∈ range k, (accH E / (h : ℚ) - (i : ℚ) / (Fintype.card β : ℚ)) ≤
      frkKH E k := by
  let Ef : (Fin h × α) → β → Bool := fun p => E p.1 p.2
  have hfc : 0 < Fintype.card (Fin h × α) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos hh hα
  have ha : acc Ef = accH E / (h : ℚ) := by
    rw [acc_eq_avg_rowProb]; unfold accH; simp_rw [acc_eq_avg_rowProb]
    rw [← sum_div, div_div, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
        Fintype.sum_prod_type]
    congr 1; ring
  have hf : frkK Ef k = frkKH E k / (h : ℚ) := by
    unfold frkKH; unfold frkK
    rw [← sum_div, div_div, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
        Fintype.sum_prod_type]
    congr 1; ring
  have hmain := frkK_ge_general Ef k hfc hβ (by rwa [ha])
  rw [ha, hf] at hmain
  have hh0 : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hh
  have hmul := mul_le_mul_of_nonneg_left hmain (le_of_lt hh0)
  rwa [mul_div_cancel₀ _ (ne_of_gt hh0)] at hmul
/-- **Pillar 3**: Explicit `k = 3` special-soundness corollary (single-query). -/
theorem frkK_three_special_soundness {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Bool) (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (hacc : 2 / (Fintype.card β : ℚ) ≤ acc E) :
    acc E * (acc E - 1 / (Fintype.card β : ℚ)) * (acc E - 2 / (Fintype.card β : ℚ)) ≤
      frkK E 3 := by
  simpa [prod_range_succ] using frkK_ge_general E 3 hα hβ (by norm_num; exact hacc)
/-- **Pillar 3**: Explicit `k = 3` special-soundness corollary (`h`-query). -/
theorem frkKH_three_special_soundness {h : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (E : Fin h → α → β → Bool) (hh : 0 < h) (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (hacc : 2 / (Fintype.card β : ℚ) ≤ accH E / (h : ℚ)) :
    accH E * (accH E / (h : ℚ) - 1 / (Fintype.card β : ℚ)) *
      (accH E / (h : ℚ) - 2 / (Fintype.card β : ℚ)) ≤ frkKH E 3 := by
  have h0 := frkKH_ge_general E 3 hh hα hβ (by norm_num; exact hacc)
  have hhq : (h : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hh
  have heq : (h : ℚ) * ∏ i ∈ range 3, (accH E / (h : ℚ) - (i : ℚ) / (Fintype.card β : ℚ)) =
      accH E * (accH E / (h : ℚ) - 1 / (Fintype.card β : ℚ)) *
        (accH E / (h : ℚ) - 2 / (Fintype.card β : ℚ)) := by
    simp [prod_range_succ]; field_simp
  rwa [heq] at h0
end Pillar3
/-! ## Pillar 4: Constructive Schnorr & Okamoto Extraction in Prime-Order Groups + 2-Rewind Soundness -/
section Pillar4
def schnorrVerify {r : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod r) G]
    (g Y R : G) (c s : ZMod r) : Prop := s • g = R + c • Y
def schnorrExtract {r : ℕ} [Fact r.Prime] (c1 c2 s1 s2 : ZMod r) : ZMod r :=
  (s1 - s2) / (c1 - c2)
/-- **Pillar 4**: Constructive Schnorr extraction in a prime-order group (`ZMod r`-module). -/
theorem schnorr_extract_group {r : ℕ} [Fact r.Prime] {G : Type*}
    [AddCommGroup G] [Module (ZMod r) G]
    {g Y R : G} {x c1 c2 s1 s2 : ZMod r}
    (hg : g ≠ 0) (hY : Y = x • g) (hc : c1 ≠ c2)
    (h1 : schnorrVerify g Y R c1 s1) (h2 : schnorrVerify g Y R c2 s2) :
    schnorrExtract c1 c2 s1 s2 = x ∧ (schnorrExtract c1 c2 s1 s2) • g = Y := by
  have hsub : (s1 - s2) • g = (c1 - c2) • Y := by rw [sub_smul, sub_smul, h1, h2]; abel
  rw [hY, smul_smul] at hsub
  have hsc : s1 - s2 - (c1 - c2) * x = 0 :=
    (smul_eq_zero.mp (by rw [sub_smul, hsub, sub_self])).resolve_right hg
  have hx : schnorrExtract c1 c2 s1 s2 = x := by
    unfold schnorrExtract; rw [div_eq_iff (sub_ne_zero.mpr hc)]; linear_combination hsc
  exact ⟨hx, by rw [hx, hY]⟩
def okamotoVerify {r : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod r) G]
    (g1 g2 Y R : G) (c sa sb : ZMod r) : Prop := sa • g1 + sb • g2 = R + c • Y
def okamotoExtract {r : ℕ} [Fact r.Prime] (c1 c2 sa1 sb1 sa2 sb2 : ZMod r) : ZMod r × ZMod r :=
  ((sa1 - sa2) / (c1 - c2), (sb1 - sb2) / (c1 - c2))
/-- **Pillar 4**: Constructive Okamoto 2-generator representation extraction & ECDLP reduction. -/
theorem okamoto_extract_group {r : ℕ} [Fact r.Prime] {G : Type*}
    [AddCommGroup G] [Module (ZMod r) G]
    {g1 g2 Y R : G} {w x1 x2 c1 c2 sa1 sb1 sa2 sb2 : ZMod r}
    (hg1 : g1 ≠ 0) (hg2 : g2 = w • g1) (hY : Y = x1 • g1 + x2 • g2) (hc : c1 ≠ c2)
    (h1 : okamotoVerify g1 g2 Y R c1 sa1 sb1) (h2 : okamotoVerify g1 g2 Y R c2 sa2 sb2) :
    let rep := okamotoExtract c1 c2 sa1 sb1 sa2 sb2
    rep.1 • g1 + rep.2 • g2 = Y ∧
    rep.1 + w * rep.2 = x1 + w * x2 ∧
    (rep.2 ≠ x2 → (x1 - rep.1) / (rep.2 - x2) = w) := by
  have hdiff : c1 - c2 ≠ 0 := sub_ne_zero.mpr hc
  have hsub : (sa1 - sa2) • g1 + (sb1 - sb2) • g2 = (c1 - c2) • Y := by
    have heq : (sa1 • g1 + sb1 • g2) - (sa2 • g1 + sb2 • g2) = (R + c1 • Y) - (R + c2 • Y) := by
      rw [h1, h2]
    calc (sa1 - sa2) • g1 + (sb1 - sb2) • g2
        = (sa1 • g1 + sb1 • g2) - (sa2 • g1 + sb2 • g2) := by rw [sub_smul, sub_smul]; abel
      _ = (R + c1 • Y) - (R + c2 • Y) := heq
      _ = (c1 - c2) • Y := by rw [sub_smul]; abel
  have hrep : (okamotoExtract c1 c2 sa1 sb1 sa2 sb2).1 • g1 +
      (okamotoExtract c1 c2 sa1 sb1 sa2 sb2).2 • g2 = Y := by
    unfold okamotoExtract
    have hi := congrArg ((c1 - c2)⁻¹ • ·) hsub
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hdiff, one_smul] at hi
    simpa only [div_eq_inv_mul] using hi
  have hcomb : (okamotoExtract c1 c2 sa1 sb1 sa2 sb2).1 +
      w * (okamotoExtract c1 c2 sa1 sb1 sa2 sb2).2 = x1 + w * x2 := by
    have heq : ((okamotoExtract c1 c2 sa1 sb1 sa2 sb2).1 +
        w * (okamotoExtract c1 c2 sa1 sb1 sa2 sb2).2 - (x1 + w * x2)) • g1 = 0 := by
      have hL : (okamotoExtract c1 c2 sa1 sb1 sa2 sb2).1 • g1 +
          (okamotoExtract c1 c2 sa1 sb1 sa2 sb2).2 • g2 =
          ((okamotoExtract c1 c2 sa1 sb1 sa2 sb2).1 +
            w * (okamotoExtract c1 c2 sa1 sb1 sa2 sb2).2) • g1 := by
        rw [hg2, smul_smul, add_smul, mul_comm]
      have hR : x1 • g1 + x2 • g2 = (x1 + w * x2) • g1 := by rw [hg2, smul_smul, add_smul, mul_comm]
      rw [sub_smul, ← hL, ← hR, hrep, hY, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right hg1)
  refine ⟨hrep, hcomb, fun hne => ?_⟩
  rw [div_eq_iff (sub_ne_zero.mpr hne)]; linear_combination -hcomb
def rewindExt {r : ℕ} [Fact r.Prime] {α β : Type*} [DecidableEq β]
    (E : α → β → Bool) (ch : β ↪ ZMod r) (resp : α → β → ZMod r)
    (a : α) (b1 b2 : β) : Option (ZMod r) :=
  if E a b1 = true ∧ E a b2 = true ∧ b1 ≠ b2 then
    some (schnorrExtract (ch b1) (ch b2) (resp a b1) (resp a b2))
  else none
noncomputable def rewindProb {r : ℕ} [Fact r.Prime] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (E : α → β → Bool) (ch : β ↪ ZMod r) (resp : α → β → ZMod r) (x : ZMod r) : ℚ :=
  ((univ.filter (fun t : α × β × β =>
    rewindExt E ch resp t.1 t.2.1 t.2.2 = some x)).card : ℚ) /
    ((Fintype.card α : ℚ) * (Fintype.card β : ℚ) ^ 2)
/-- **Pillar 4**: End-to-end 2-rewind ECDLP soundness `acc*(acc - 1/|β|) ≤ frk ≤ Pr[extract = x]`. -/
theorem two_rewind_ecdlp_soundness {r : ℕ} [Fact r.Prime] {G α β : Type*}
    [AddCommGroup G] [Module (ZMod r) G] [Fintype α] [Fintype β] [DecidableEq β]
    (g Y : G) (x : ZMod r) (hg : g ≠ 0) (hY : Y = x • g)
    (commit : α → G) (ch : β ↪ ZMod r) (resp : α → β → ZMod r) (E : α → β → Bool)
    (hver : ∀ a b, E a b = true → schnorrVerify g Y (commit a) (ch b) (resp a b))
    (hα : (Fintype.card α : ℚ) ≠ 0) (hβ : (Fintype.card β : ℚ) ≠ 0) :
    acc E * (acc E - 1 / (Fintype.card β : ℚ)) ≤ rewindProb E ch resp x ∧
    frk E ≤ rewindProb E ch resp x := by
  have hsub : univ.filter (fun t : α × β × β =>
        E t.1 t.2.1 = true ∧ E t.1 t.2.2 = true ∧ t.2.1 ≠ t.2.2) ⊆
      univ.filter (fun t : α × β × β => rewindExt E ch resp t.1 t.2.1 t.2.2 = some x) := by
    intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    rcases ht with ⟨h1, h2, hne⟩
    unfold rewindExt; rw [if_pos ⟨h1, h2, hne⟩]; congr 1
    exact (schnorr_extract_group hg hY (ch.injective.ne hne)
      (hver t.1 t.2.1 h1) (hver t.1 t.2.2 h2)).1
  have hfrk : frk E ≤ rewindProb E ch resp x := by
    unfold frk rewindProb forkPairs
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub)
      (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  exact ⟨le_trans (frk_ge_acc_bound E hα hβ) hfrk, hfrk⟩
end Pillar4
/-! ## Pillar 5: j = 0 CM G6 Eigenvalues, G6-Orbit Extraction & Shoup / G6 GGM Composition -/
section Pillar5
def g6Scalars {R : Type*} [CommRing R] (lam : R) : List R :=
  [1, -1, lam, -lam, lam ^ 2, -(lam ^ 2)]
/-- **Pillar 5**: `j = 0` CM G6 eigenvalue theorem (`lam^2 + lam + 1 = 0 → lam^3 = 1 ∧ ∀ u ∈ G6, u^6 = 1`). -/
theorem g6_eigenvalues_sixth_power {R : Type*} [CommRing R] {lam : R}
    (hlam : lam ^ 2 + lam + 1 = 0) :
    lam ^ 3 = 1 ∧ ∀ u ∈ g6Scalars lam, u ^ 6 = 1 := by
  have h3 : lam ^ 3 = 1 := by
    have : lam ^ 3 - 1 = (lam - 1) * (lam ^ 2 + lam + 1) := by ring
    rw [hlam, mul_zero] at this; exact sub_eq_zero.mp this
  refine ⟨h3, fun u hu => ?_⟩
  simp only [g6Scalars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with hu | hu | hu | hu | hu | hu <;> rw [hu]
  · norm_num
  · norm_num
  · calc lam ^ 6 = (lam ^ 3) ^ 2 := by ring
      _ = 1 := by rw [h3]; ring
  · calc (-lam) ^ 6 = (lam ^ 3) ^ 2 := by ring
      _ = 1 := by rw [h3]; ring
  · calc (lam ^ 2) ^ 6 = (lam ^ 3) ^ 4 := by ring
      _ = 1 := by rw [h3]; ring
  · calc (-(lam ^ 2)) ^ 6 = (lam ^ 3) ^ 4 := by ring
      _ = 1 := by rw [h3]; ring
def g6SchnorrVerify {r : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod r) G]
    (g Y R : G) (u c s : ZMod r) : Prop := s • g = u • R + c • Y
def g6OrbitExtract {r : ℕ} [Fact r.Prime] (u1 u2 c1 c2 s1 s2 : ZMod r) : ZMod r :=
  (u2 * s1 - u1 * s2) / (u2 * c1 - u1 * c2)
/-- **Pillar 5**: Constructive G6-orbit / x-only commitment Schnorr extraction in prime-order groups. -/
theorem g6_orbit_extract_group {r : ℕ} [Fact r.Prime] {G : Type*}
    [AddCommGroup G] [Module (ZMod r) G]
    {g Y R : G} {x u1 u2 c1 c2 s1 s2 : ZMod r}
    (hg : g ≠ 0) (hY : Y = x • g) (hden : u2 * c1 - u1 * c2 ≠ 0)
    (h1 : g6SchnorrVerify g Y R u1 c1 s1) (h2 : g6SchnorrVerify g Y R u2 c2 s2) :
    g6OrbitExtract u1 u2 c1 c2 s1 s2 = x ∧ (g6OrbitExtract u1 u2 c1 c2 s1 s2) • g = Y := by
  have h1' := congrArg (u2 • ·) h1
  have h2' := congrArg (u1 • ·) h2
  simp only [smul_add, smul_smul] at h1' h2'
  have hR : (u2 * u1) • R = (u1 * u2) • R := by rw [mul_comm]
  have hdiff : (u2 * s1 - u1 * s2) • g = (u2 * c1 - u1 * c2) • Y := by
    calc (u2 * s1 - u1 * s2) • g = (u2 * s1) • g - (u1 * s2) • g := sub_smul _ _ _
      _ = ((u2 * u1) • R + (u2 * c1) • Y) - ((u1 * u2) • R + (u1 * c2) • Y) := by rw [h1', h2']
      _ = (u2 * c1) • Y - (u1 * c2) • Y := by rw [hR]; abel
      _ = (u2 * c1 - u1 * c2) • Y := (sub_smul _ _ _).symm
  rw [hY, smul_smul] at hdiff
  have hsc : u2 * s1 - u1 * s2 - (u2 * c1 - u1 * c2) * x = 0 :=
    (smul_eq_zero.mp (by rw [sub_smul, hdiff, sub_self])).resolve_right hg
  have hx : g6OrbitExtract u1 u2 c1 c2 s1 s2 = x := by
    unfold g6OrbitExtract; rw [div_eq_iff hden]; linear_combination hsc
  exact ⟨hx, by rw [hx, hY]⟩
/-- **Pillar 5**: x-only negation special case (`u1 = 1, u2 = -1`). -/
theorem x_only_negation_extract {r : ℕ} [Fact r.Prime] {G : Type*}
    [AddCommGroup G] [Module (ZMod r) G]
    {g Y R : G} {x c1 c2 s1 s2 : ZMod r}
    (hg : g ≠ 0) (hY : Y = x • g) (hden : c1 + c2 ≠ 0)
    (h1 : g6SchnorrVerify g Y R 1 c1 s1) (h2 : g6SchnorrVerify g Y R (-1) c2 s2) :
    (s1 + s2) / (c1 + c2) = x := by
  have hden' : (-1 : ZMod r) * c1 - 1 * c2 ≠ 0 := fun h0 => hden (by linear_combination -h0)
  have h := (g6_orbit_extract_group hg hY hden' h1 h2).1
  unfold g6OrbitExtract at h
  have heq : ((-1 : ZMod r) * s1 - 1 * s2) / ((-1 : ZMod r) * c1 - 1 * c2) = (s1 + s2) / (c1 + c2) := by
    rw [show (-1 : ZMod r) * s1 - 1 * s2 = -(s1 + s2) by ring,
        show (-1 : ZMod r) * c1 - 1 * c2 = -(c1 + c2) by ring, neg_div_neg_eq]
  rwa [heq] at h
/-- At most 6 elements satisfy `t^6 = 1` in any finite field. -/
theorem sixth_roots_card_le_six (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    (univ.filter (fun t : K => t ^ 6 = 1)).card ≤ 6 := by
  let p : Polynomial K := Polynomial.X ^ 6 - 1
  have hp_ne : p ≠ 0 := fun h0 => by
    have := congrArg (fun q : Polynomial K => q.coeff 6) h0
    simp [p, Polynomial.coeff_one, Polynomial.coeff_X_pow] at this
  have hdeg : p.natDegree ≤ 6 :=
    le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
  have hsub : univ.filter (fun t : K => t ^ 6 = 1) ⊆ p.roots.toFinset := fun t ht => by
    simp only [mem_filter, mem_univ, true_and] at ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
    simp [p, ht]
  exact le_trans (card_le_card hsub)
    (le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' p) hdeg))
/-- **Pillar 5**: At most 6 bad challenges `c2` satisfy `u2 * c1 - u1 * c2 = 0` for `u2^6 = 1`. -/
theorem g6_bad_challenges_le_six {r : ℕ} [Fact r.Prime] (u1 c1 : ZMod r) (hu1 : u1 ≠ 0) :
    (univ.filter (fun c2 : ZMod r =>
      ∃ u2 : ZMod r, u2 ^ 6 = 1 ∧ u2 * c1 - u1 * c2 = 0)).card ≤ 6 := by
  let roots6 : Finset (ZMod r) := univ.filter (fun t : ZMod r => t ^ 6 = 1)
  have hsub : univ.filter (fun c2 : ZMod r =>
        ∃ u2 : ZMod r, u2 ^ 6 = 1 ∧ u2 * c1 - u1 * c2 = 0) ⊆
      roots6.image (fun u2 => u2 * c1 / u1) := fun c2 hc2 => by
    simp only [mem_filter, mem_univ, true_and] at hc2
    rcases hc2 with ⟨u2, hu2, heq⟩
    exact mem_image.mpr ⟨u2, by simp [roots6, hu2], by rw [div_eq_iff hu1]; linear_combination heq⟩
  exact le_trans (card_le_card hsub)
    (le_trans card_image_le (sixth_roots_card_le_six (ZMod r)))
def shoupCol {r : ℕ} [NeZero r] (q : ℕ) (a b : Fin (q + 1) → ZMod r) : Finset (ZMod r) :=
  univ.filter (fun x : ZMod r =>
    ∃ i j : Fin (q + 1), i < j ∧ (a i ≠ a j ∨ b i ≠ b j) ∧ a i + b i * x = a j + b j * x)
def g6Col {r : ℕ} [NeZero r] (q : ℕ) (a b : Fin (q + 1) → ZMod r) : Finset (ZMod r) :=
  univ.filter (fun x : ZMod r =>
    ∃ i j : Fin (q + 1), ∃ u : ZMod r, i < j ∧ u ^ 6 = 1 ∧
      (a i ≠ u * a j ∨ b i ≠ u * b j) ∧ a i + b i * x = u * (a j + b j * x))
lemma linear_eq_card_le_one {r : ℕ} [Fact r.Prime] (c d : ZMod r) (hne : c ≠ 0 ∨ d ≠ 0) :
    (univ.filter (fun x : ZMod r => c + d * x = 0)).card ≤ 1 := by
  by_cases hd : d = 0
  · have hc := hne.resolve_right (not_not.mpr hd)
    have : univ.filter (fun x : ZMod r => c + d * x = 0) = ∅ := by ext x; simp [hd, hc]
    simp [this]
  · have hsub : univ.filter (fun x : ZMod r => c + d * x = 0) ⊆ {-(c / d)} := fun x hx => by
      simp only [mem_filter, mem_univ, true_and, mem_singleton] at hx ⊢
      rw [← neg_div, eq_div_iff hd]; linear_combination hx
    exact le_trans (card_le_card hsub) (by simp)
lemma pairs_card_eq (n : ℕ) :
    (univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = n * (n - 1) / 2 := by
  have hbij : (univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card =
      ((univ : Finset (Fin n)).powersetCard 2).card :=
    card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n)))
      (fun p hp => by
        simp only [mem_filter, mem_univ, true_and] at hp
        exact mem_powersetCard.mpr ⟨subset_univ _, card_pair (ne_of_lt hp)⟩)
      (fun p1 hp1 p2 hp2 heq => by
        simp only [mem_filter, mem_univ, true_and] at hp1 hp2
        have h1 : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin n)) := by rw [← heq]; simp
        have h2 : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin n)) := by rw [← heq]; simp
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
        · exfalso; exact ne_of_lt hp1 (h1a.trans h2a.symm)
        · exact Prod.ext h1a h2b
        · exfalso; omega
        · exfalso; exact ne_of_lt hp1 (h1b.trans h2b.symm))
      (fun s hs => by
        rcases card_eq_two.mp (mem_powersetCard.mp hs).2 with ⟨x, y, hxy, rfl⟩
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨(x, y), by simp [hlt], rfl⟩
        · exact ⟨(y, x), by simp [hgt], pair_comm y x⟩)
  rw [hbij, card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_two_right]
/-- **Pillar 5**: Self-contained Shoup generic-group collision upper bound `≤ (q + 1) * q / 2`. -/
theorem shoup_collision_card_le {r : ℕ} [Fact r.Prime] (q : ℕ) (a b : Fin (q + 1) → ZMod r) :
    (shoupCol q a b).card ≤ (q + 1) * q / 2 := by
  let pairs := univ.filter (fun p : Fin (q + 1) × Fin (q + 1) => p.1 < p.2)
  let bad : Fin (q + 1) × Fin (q + 1) → Finset (ZMod r) := fun p =>
    if a p.1 ≠ a p.2 ∨ b p.1 ≠ b p.2 then
      univ.filter (fun x : ZMod r => (a p.1 - a p.2) + (b p.1 - b p.2) * x = 0)
    else ∅
  have hsub : shoupCol q a b ⊆ pairs.biUnion bad := fun x hx => by
    simp only [shoupCol, mem_filter, mem_univ, true_and] at hx
    rcases hx with ⟨i, j, hij, hne, heq⟩
    exact mem_biUnion.mpr ⟨(i, j), by simp [pairs, hij], by
      simp only [bad, if_pos hne, mem_filter, mem_univ, true_and]; linear_combination heq⟩
  calc (shoupCol q a b).card ≤ (pairs.biUnion bad).card := card_le_card hsub
    _ ≤ ∑ p ∈ pairs, (bad p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ pairs, 1 := sum_le_sum fun p _ => by
        by_cases hne : a p.1 ≠ a p.2 ∨ b p.1 ≠ b p.2
        · simp only [bad, if_pos hne]
          exact linear_eq_card_le_one _ _ (hne.imp sub_ne_zero.mpr sub_ne_zero.mpr)
        · simp [bad, hne]
    _ = (q + 1) * q / 2 := by simpa using pairs_card_eq (q + 1)
/-- **Pillar 5**: Self-contained G6 orbit-oracle GGM collision bound `≤ 6 * ((q + 1) * q / 2)`. -/
theorem g6_collision_card_le {r : ℕ} [Fact r.Prime] (q : ℕ) (a b : Fin (q + 1) → ZMod r) :
    (g6Col q a b).card ≤ 6 * ((q + 1) * q / 2) := by
  let pairs := univ.filter (fun p : Fin (q + 1) × Fin (q + 1) => p.1 < p.2)
  let roots6 : Finset (ZMod r) := univ.filter (fun u : ZMod r => u ^ 6 = 1)
  let triples := pairs ×ˢ roots6
  let bad : (Fin (q + 1) × Fin (q + 1)) × ZMod r → Finset (ZMod r) := fun t =>
    if a t.1.1 ≠ t.2 * a t.1.2 ∨ b t.1.1 ≠ t.2 * b t.1.2 then
      univ.filter (fun x : ZMod r =>
        (a t.1.1 - t.2 * a t.1.2) + (b t.1.1 - t.2 * b t.1.2) * x = 0)
    else ∅
  have hsub : g6Col q a b ⊆ triples.biUnion bad := fun x hx => by
    simp only [g6Col, mem_filter, mem_univ, true_and] at hx
    rcases hx with ⟨i, j, u, hij, hu, hne, heq⟩
    exact mem_biUnion.mpr ⟨((i, j), u),
      mem_product.mpr ⟨by simp [pairs, hij], by simp [roots6, hu]⟩, by
      simp only [bad, if_pos hne, mem_filter, mem_univ, true_and]; linear_combination heq⟩
  calc (g6Col q a b).card ≤ (triples.biUnion bad).card := card_le_card hsub
    _ ≤ ∑ t ∈ triples, (bad t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ triples, 1 := sum_le_sum fun t _ => by
        by_cases hne : a t.1.1 ≠ t.2 * a t.1.2 ∨ b t.1.1 ≠ t.2 * b t.1.2
        · simp only [bad, if_pos hne]
          exact linear_eq_card_le_one _ _ (hne.imp sub_ne_zero.mpr sub_ne_zero.mpr)
        · simp [bad, hne]
    _ = pairs.card * roots6.card := by simp [triples, card_product]
    _ ≤ pairs.card * 6 := Nat.mul_le_mul_left _ (sixth_roots_card_le_six (ZMod r))
    _ = 6 * ((q + 1) * q / 2) := by
        rw [mul_comm]; exact congrArg (6 * ·) (by simpa [pairs] using pairs_card_eq (q + 1))
/-- **Pillar 5**: Composition of general Shoup GGM bound with Bellare-Neven 2-rewind extraction:
`acc^2 * r ≤ 2 * h * ((2 * q + 1) * q + 1)`, preserving the `Ω(√r)` query barrier. -/
theorem shoup_ggm_forking_composition {h q r : ℕ} {acc B : ℚ}
    (hh : 0 < h) (hr : 0 < r) (hB : 0 < B) (hacc_large : 2 * (h : ℚ) / B ≤ acc)
    (hcomp : acc * (acc / (h : ℚ) - 1 / B) ≤ (((2 * q + 1) * q + 1 : ℕ) : ℚ) / (r : ℚ)) :
    acc ^ 2 * (r : ℚ) ≤ 2 * (h : ℚ) * (((2 * q + 1) * q + 1 : ℕ) : ℚ) := by
  have hh0 : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hh
  have hr0 : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hacc0 : 0 ≤ acc := le_trans (div_nonneg (by positivity) (le_of_lt hB)) hacc_large
  have hhalf : acc / (2 * (h : ℚ)) ≤ acc / (h : ℚ) - 1 / B := by
    have h1 : 1 / B ≤ acc / (2 * (h : ℚ)) := by
      rw [div_le_div_iff₀ hB (by positivity)]; rw [div_le_iff₀ hB] at hacc_large; linarith
    have h2 : acc / (h : ℚ) = acc / (2 * (h : ℚ)) + acc / (2 * (h : ℚ)) := by field_simp; ring
    linarith
  have hchain : acc ^ 2 / (2 * (h : ℚ)) ≤ (((2 * q + 1) * q + 1 : ℕ) : ℚ) / (r : ℚ) :=
    le_trans (by have := mul_le_mul_of_nonneg_left hhalf hacc0; rwa [show acc * (acc / (2 * (h : ℚ))) = acc ^ 2 / (2 * (h : ℚ)) by ring] at this) hcomp
  rw [div_le_div_iff₀ (by positivity) hr0] at hchain; linarith
/-- **Pillar 5**: Composition of G6 orbit-oracle GGM bound with G6-orbit 2-rewind extraction:
`acc^2 * (r / 6) ≤ 2 * h * ((2 * q + 1) * q + 1)` — at most a `√6` constant factor in queries,
strictly preserving `Ω(√(r / 6))`. -/
theorem g6_orbit_ggm_forking_composition {h q r : ℕ} {acc B : ℚ}
    (hh : 0 < h) (hr : 0 < r) (hB : 0 < B) (hacc_large : 12 * (h : ℚ) / B ≤ acc)
    (hcomp : acc * (acc / (h : ℚ) - 6 / B) ≤
      ((6 * ((2 * q + 1) * q) + 1 : ℕ) : ℚ) / (r : ℚ)) :
    acc ^ 2 * ((r : ℚ) / 6) ≤ 2 * (h : ℚ) * (((2 * q + 1) * q + 1 : ℕ) : ℚ) := by
  have hh0 : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hh
  have hr0 : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hacc0 : 0 ≤ acc := le_trans (div_nonneg (by positivity) (le_of_lt hB)) hacc_large
  have hhalf : acc / (2 * (h : ℚ)) ≤ acc / (h : ℚ) - 6 / B := by
    have h1 : 6 / B ≤ acc / (2 * (h : ℚ)) := by
      rw [div_le_div_iff₀ hB (by positivity)]; rw [div_le_iff₀ hB] at hacc_large; linarith
    have h2 : acc / (h : ℚ) = acc / (2 * (h : ℚ)) + acc / (2 * (h : ℚ)) := by field_simp; ring
    linarith
  have hchain : acc ^ 2 / (2 * (h : ℚ)) ≤ ((6 * ((2 * q + 1) * q) + 1 : ℕ) : ℚ) / (r : ℚ) :=
    le_trans (by have := mul_le_mul_of_nonneg_left hhalf hacc0; rwa [show acc * (acc / (2 * (h : ℚ))) = acc ^ 2 / (2 * (h : ℚ)) by ring] at this) hcomp
  rw [div_le_div_iff₀ (by positivity) hr0] at hchain
  push_cast at hchain ⊢; linarith
end Pillar5
end GeneralForkingECDLP
