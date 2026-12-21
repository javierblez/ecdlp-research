import Mathlib

/-!
# Lovász Local Lemma (1975) & Combinatorial Applications

Standalone Lean 4 + Mathlib formalization proved 100% from scratch on finite
discrete probability spaces without invoking measure-theoretic independence:

1. **Discrete Probability Space & Mutual Independence**: Nonnegative normalized
   weight function `w : Ω → ℝ` (`∑ ω, w ω = 1`), event probability `prob w E`,
   avoidance event `avoid B S = {ω | ∀ j ∈ S, ω ∉ B j}`, and mutual independence
   of an event from a family of events.
2. **Division-Free Asymmetric LLL Induction (`lll_asymmetric_induction`)**:
   Simultaneous strong induction on `S.card` proving BOTH
   `∏ j ∈ S, (1 - x j) ≤ prob w (avoid B S)` and
   `prob w (B i ∩ avoid B S) ≤ x i * prob w (avoid B S)` for all `i ∉ S`.
3. **Asymmetric Lovász Local Lemma (`lovasz_local_lemma_asymmetric`)**:
   Guarantees `0 < ∏ i, (1 - x i) ≤ prob w (avoid B Finset.univ)` and hence
   explicit existence of an outcome `ω : Ω` avoiding ALL bad events `B i`.
4. **Symmetric Lovász Local Lemma (`lovasz_local_lemma_symmetric`, `lovasz_local_lemma_four`)**:
   Derives both the classic exponential threshold `Real.exp 1 * p * (d + 1) ≤ 1`
   (proving `(1 - 1/(d+1))^d ≥ (exp 1)⁻¹` from `Real.add_one_le_exp`) and the
   elementary threshold `4 * p * d ≤ 1`.
5. **Combinatorial Applications**:
   - **k-SAT Satisfiability (`k_sat_lovasz_local_lemma`)**: Any `k`-CNF formula
     where each clause shares variables with at most `d` others and
     `Real.exp 1 * (d + 1) ≤ 2 ^ k` is satisfiable.
   - **Hypergraph 2-Coloring (`hypergraph_two_coloring_lll`)**: Any `k`-uniform
     hypergraph (`k ≥ 1`) where each edge intersects at most `d` others and
     `Real.exp 1 * (d + 1) ≤ 2 ^ (k - 1)` is properly 2-colorable.
-/

namespace LovaszLocalLemma

/-! ### Part 1: Finite Discrete Probability Spaces & Avoidance Events -/

section DiscreteProb

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Probability of a finite event `E : Finset Ω` under weight function `w : Ω → ℝ`. -/
def prob (w : Ω → ℝ) (E : Finset Ω) : ℝ :=
  ∑ ω ∈ E, w ω

/-- The event that an outcome `ω` avoids every bad event `B j` for `j ∈ S`. -/
def avoid {n : ℕ} (B : Fin n → Finset Ω) (S : Finset (Fin n)) : Finset Ω :=
  Finset.univ.filter fun ω => ∀ j ∈ S, ω ∉ B j

/-- Event `A` is mutually independent of the family `{B j | j ∈ J}` under `w`
    whenever `P(A ∩ avoid B T) = P(A) * P(avoid B T)` for every `T ⊆ J`. -/
def MutuallyIndep {n : ℕ} (w : Ω → ℝ) (A : Finset Ω)
    (B : Fin n → Finset Ω) (J : Finset (Fin n)) : Prop :=
  ∀ T ⊆ J, prob w (A ∩ avoid B T) = prob w A * prob w (avoid B T)

omit [Fintype Ω] [DecidableEq Ω] in
private lemma prob_nonneg {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (E : Finset Ω) :
    0 ≤ prob w E :=
  Finset.sum_nonneg fun ω _ => hw ω

omit [Fintype Ω] [DecidableEq Ω] in
private lemma prob_mono {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {E F : Finset Ω} (h : E ⊆ F) :
    prob w E ≤ prob w F :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun ω _ _ => hw ω

private lemma avoid_empty {n : ℕ} (B : Fin n → Finset Ω) :
    avoid B ∅ = Finset.univ := by
  ext ω; simp [avoid]

private lemma avoid_subset_of_subset {n : ℕ} (B : Fin n → Finset Ω)
    {S T : Finset (Fin n)} (h : S ⊆ T) :
    avoid B T ⊆ avoid B S := by
  intro ω hω
  simp only [avoid, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact fun j hj => hω j (h hj)

private lemma prob_avoid_insert {n : ℕ} (w : Ω → ℝ) (B : Fin n → Finset Ω)
    (i : Fin n) (S : Finset (Fin n)) :
    prob w (avoid B (insert i S)) + prob w (B i ∩ avoid B S) = prob w (avoid B S) := by
  unfold prob
  rw [← Finset.sum_union]
  · congr 1
    ext ω
    simp only [Finset.mem_union, Finset.mem_inter, avoid, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact fun j hj => h j (Or.inr hj)
      · exact h
    · intro h
      by_cases hi : ω ∈ B i
      · exact Or.inr ⟨hi, h⟩
      · left
        rintro j (rfl | hj)
        · exact hi
        · exact h j hj
  · rw [Finset.disjoint_left]
    intro ω h1 h2
    have hnot := (Finset.mem_filter.mp h1).2 i (Finset.mem_insert_self i S)
    exact hnot (Finset.mem_inter.mp h2).1

private lemma prod_one_sub_pos {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ j ∈ s, x j < 1) : 0 < ∏ j ∈ s, (1 - x j) :=
  Finset.prod_pos fun j hj => sub_pos.mpr (hx j hj)

private lemma prod_one_sub_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) {x : ι → ℝ}
    (hx0 : ∀ j ∈ s, 0 ≤ x j) (hx1 : ∀ j ∈ s, x j < 1) :
    ∏ j ∈ s, (1 - x j) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha0 : 0 ≤ 1 - x a := by linarith [hx1 a (Finset.mem_insert_self a s)]
    have ha1 : 1 - x a ≤ 1 := by linarith [hx0 a (Finset.mem_insert_self a s)]
    have hs1 : ∏ j ∈ s, (1 - x j) ≤ 1 :=
      ih (fun j hj => hx0 j (Finset.mem_insert_of_mem hj))
         (fun j hj => hx1 j (Finset.mem_insert_of_mem hj))
    have hs0 : 0 ≤ ∏ j ∈ s, (1 - x j) :=
      Finset.prod_nonneg fun j hj => by linarith [hx1 j (Finset.mem_insert_of_mem hj)]
    nlinarith

private lemma prod_one_sub_anti {ι : Type*} [DecidableEq ι] {s t : Finset ι} (hst : s ⊆ t)
    {x : ι → ℝ} (hx0 : ∀ j ∈ t, 0 ≤ x j) (hx1 : ∀ j ∈ t, x j < 1) :
    ∏ j ∈ t, (1 - x j) ≤ ∏ j ∈ s, (1 - x j) := by
  have hsplit : ∏ j ∈ t, (1 - x j) = (∏ j ∈ s, (1 - x j)) * ∏ j ∈ t \ s, (1 - x j) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hst]
  rw [hsplit]
  have hs0 : 0 ≤ ∏ j ∈ s, (1 - x j) :=
    Finset.prod_nonneg fun j hj => by linarith [hx1 j (hst hj)]
  have hrem : ∏ j ∈ t \ s, (1 - x j) ≤ 1 :=
    prod_one_sub_le_one (t \ s)
      (fun j hj => hx0 j (Finset.mem_sdiff.mp hj).1)
      (fun j hj => hx1 j (Finset.mem_sdiff.mp hj).1)
  nlinarith

/-! ### Part 2: Asymmetric Lovász Local Lemma (1975) -/

/-- **Core Division-Free LLL Strong Induction**:
    Under the asymmetric LLL hypotheses, for EVERY subset `S : Finset (Fin n)`:
    1. `∏ j ∈ S, (1 - x j) ≤ prob w (avoid B S)`, and
    2. for every `i ∉ S`, `prob w (B i ∩ avoid B S) ≤ x i * prob w (avoid B S)`. -/
theorem lll_asymmetric_induction {n : ℕ} {w : Ω → ℝ}
    (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    {B : Fin n → Finset Ω} {Γ : Fin n → Finset (Fin n)} {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hindep : ∀ i, MutuallyIndep w (B i) B (Finset.univ \ insert i (Γ i)))
    (hbound : ∀ i, prob w (B i) ≤ x i * ∏ j ∈ Γ i, (1 - x j)) :
    ∀ S : Finset (Fin n),
      (∏ j ∈ S, (1 - x j)) ≤ prob w (avoid B S) ∧
      ∀ i ∉ S, prob w (B i ∩ avoid B S) ≤ x i * prob w (avoid B S) := by
  suffices ∀ m : ℕ, ∀ S : Finset (Fin n), S.card = m →
      (∏ j ∈ S, (1 - x j)) ≤ prob w (avoid B S) ∧
      ∀ i ∉ S, prob w (B i ∩ avoid B S) ≤ x i * prob w (avoid B S) from
    fun S => this S.card S rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S hScard
    constructor
    · -- Part 1: `∏ j ∈ S, (1 - x j) ≤ prob w (avoid B S)`
      rcases S.eq_empty_or_nonempty with rfl | ⟨a, haS⟩
      · simp [avoid_empty, prob, hw_sum]
      · let S' := S.erase a
        have hS'card : S'.card < m := by
          rw [← hScard]; exact Finset.card_erase_lt_of_mem haS
        obtain ⟨hprod', hcond'⟩ := ih S'.card hS'card S' rfl
        have haNot : a ∉ S' := Finset.notMem_erase a S
        have hS_eq : insert a S' = S := Finset.insert_erase haS
        have hadd := prob_avoid_insert w B a S'
        rw [hS_eq] at hadd
        have hba := hcond' a haNot
        have h1 : (1 - x a) * prob w (avoid B S') ≤ prob w (avoid B S) := by linarith
        have hxa_pos : 0 ≤ 1 - x a := by linarith [hx1 a]
        calc ∏ j ∈ S, (1 - x j) = ∏ j ∈ insert a S', (1 - x j) := by rw [hS_eq]
          _ = (1 - x a) * ∏ j ∈ S', (1 - x j) := Finset.prod_insert haNot
          _ ≤ (1 - x a) * prob w (avoid B S') := mul_le_mul_of_nonneg_left hprod' hxa_pos
          _ ≤ prob w (avoid B S) := h1
    · -- Part 2: `∀ i ∉ S, prob w (B i ∩ avoid B S) ≤ x i * prob w (avoid B S)`
      intro i hiS
      let S₁ : Finset (Fin n) := S ∩ Γ i
      let S₂ : Finset (Fin n) := S \ Γ i
      have hS_split : S₁ ∪ S₂ = S := by
        ext j; simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hS12_disj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j hj1 hj2 =>
        (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).2
      have hS₂_sub_indep : S₂ ⊆ Finset.univ \ insert i (Γ i) := by
        intro j hj
        have hjS := (Finset.mem_sdiff.mp hj).1
        have hjG := (Finset.mem_sdiff.mp hj).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, ?_⟩
        intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hmemG
        · exact hiS hjS
        · exact hjG hmemG
      -- Step A: Numerator bound via mutual independence from S₂:
      have hnum : prob w (B i ∩ avoid B S) ≤
          (x i * ∏ j ∈ Γ i, (1 - x j)) * prob w (avoid B S₂) := by
        have hsub : B i ∩ avoid B S ⊆ B i ∩ avoid B S₂ :=
          Finset.inter_subset_inter_left (avoid_subset_of_subset B Finset.sdiff_subset)
        calc prob w (B i ∩ avoid B S)
            ≤ prob w (B i ∩ avoid B S₂) := prob_mono hw_nn hsub
          _ = prob w (B i) * prob w (avoid B S₂) := hindep i S₂ hS₂_sub_indep
          _ ≤ (x i * ∏ j ∈ Γ i, (1 - x j)) * prob w (avoid B S₂) :=
              mul_le_mul_of_nonneg_right (hbound i) (prob_nonneg hw_nn _)
      -- Step B: Denominator chain bound: `prob w (avoid B (T ∪ S₂)) ≥ (∏_{j ∈ T} (1 - x j)) * prob w (avoid B S₂)`
      -- for every `T ⊆ S₁`!
      have hchain : ∀ T : Finset (Fin n), T ⊆ S₁ →
          (∏ j ∈ T, (1 - x j)) * prob w (avoid B S₂) ≤ prob w (avoid B (T ∪ S₂)) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert a T haT ihT =>
          intro hTsub
          have haS₁ : a ∈ S₁ := hTsub (Finset.mem_insert_self a T)
          have hTsub' : T ⊆ S₁ := fun j hj => hTsub (Finset.mem_insert_of_mem hj)
          have haS₂ : a ∉ S₂ := Finset.disjoint_left.mp hS12_disj haS₁
          have ha_not_TS₂ : a ∉ T ∪ S₂ := by
            simp only [Finset.mem_union, not_or]; exact ⟨haT, haS₂⟩
          have hTS₂_sub_S : T ∪ S₂ ⊆ S := by
            rw [← hS_split]; exact Finset.union_subset_union_left hTsub'
          have hTS₂_lt : (T ∪ S₂).card < m := by
            rw [← hScard]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTS₂_sub_S, fun heq =>
              ha_not_TS₂ (heq.symm ▸ Finset.mem_inter.mp haS₁ |>.1)⟩)
          have hcond_a := (ih (T ∪ S₂).card hTS₂_lt (T ∪ S₂) rfl).2 a ha_not_TS₂
          have hadd := prob_avoid_insert w B a (T ∪ S₂)
          rw [← Finset.insert_union] at hadd
          have hstep : (1 - x a) * prob w (avoid B (T ∪ S₂)) ≤ prob w (avoid B (insert a T ∪ S₂)) := by
            linarith
          have hih := ihT hTsub'
          have hxa_nn : 0 ≤ 1 - x a := by linarith [hx1 a]
          rw [Finset.prod_insert haT, mul_assoc]
          exact le_trans (mul_le_mul_of_nonneg_left hih hxa_nn) hstep
      have hdenom : (∏ j ∈ S₁, (1 - x j)) * prob w (avoid B S₂) ≤ prob w (avoid B S) := by
        rw [← hS_split]; exact hchain S₁ (Finset.Subset.refl S₁)
      have hprod_le : ∏ j ∈ Γ i, (1 - x j) ≤ ∏ j ∈ S₁, (1 - x j) :=
        prod_one_sub_anti Finset.inter_subset_right (fun j _ => hx0 j) (fun j _ => hx1 j)
      have hpS₂_nn : 0 ≤ prob w (avoid B S₂) := prob_nonneg hw_nn _
      calc prob w (B i ∩ avoid B S)
          ≤ (x i * ∏ j ∈ Γ i, (1 - x j)) * prob w (avoid B S₂) := hnum
        _ = x i * ((∏ j ∈ Γ i, (1 - x j)) * prob w (avoid B S₂)) := by ring
        _ ≤ x i * ((∏ j ∈ S₁, (1 - x j)) * prob w (avoid B S₂)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod_le hpS₂_nn) (hx0 i)
        _ ≤ x i * prob w (avoid B S) := mul_le_mul_of_nonneg_left hdenom (hx0 i)

/-- **Asymmetric Lovász Local Lemma (1975)**:
    If each bad event `B i` is mutually independent of all `B j` outside `{i} ∪ Γ i`,
    and there exist `x i ∈ [0, 1)` with `P(B i) ≤ x i * ∏_{j ∈ Γ i} (1 - x j)`,
    then `P(⋂ i, B iᶜ) ≥ ∏ i, (1 - x i) > 0`, and in particular there exists an
    outcome `ω : Ω` avoiding ALL bad events simultaneously. -/
theorem lovasz_local_lemma_asymmetric {n : ℕ} {w : Ω → ℝ}
    (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    {B : Fin n → Finset Ω} {Γ : Fin n → Finset (Fin n)} {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hindep : ∀ i, MutuallyIndep w (B i) B (Finset.univ \ insert i (Γ i)))
    (hbound : ∀ i, prob w (B i) ≤ x i * ∏ j ∈ Γ i, (1 - x j)) :
    0 < ∏ i : Fin n, (1 - x i) ∧
    (∏ i : Fin n, (1 - x i)) ≤ prob w (avoid B Finset.univ) ∧
    ∃ ω : Ω, ∀ i : Fin n, ω ∉ B i := by
  have hpos : 0 < ∏ i : Fin n, (1 - x i) := prod_one_sub_pos Finset.univ fun i _ => hx1 i
  have hprob : (∏ i : Fin n, (1 - x i)) ≤ prob w (avoid B Finset.univ) :=
    (lll_asymmetric_induction hw_nn hw_sum hx0 hx1 hindep hbound Finset.univ).1
  have hne : (avoid B Finset.univ).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hp0 : prob w (avoid B Finset.univ) = 0 := by simp [prob, hemp]
    linarith
  obtain ⟨ω, hω⟩ := hne
  exact ⟨hpos, hprob, ω, fun i => (Finset.mem_filter.mp hω).2 i (Finset.mem_univ i)⟩

/-! ### Part 3: Symmetric Lovász Local Lemma (Exponential `e·p·(d+1) ≤ 1` & `4·p·d ≤ 1`) -/

/-- Elementary exponential bound: for every `d : ℕ` (`1 ≤ d`),
    `(Real.exp 1)⁻¹ ≤ (1 - 1 / (d + 1 : ℝ)) ^ d`. -/
private lemma inv_exp_le_one_sub_inv_pow (d : ℕ) (hd : 1 ≤ d) :
    (Real.exp 1)⁻¹ ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have h1 : 1 + 1 / (d : ℝ) ≤ Real.exp (1 / (d : ℝ)) := by
    have := Real.add_one_le_exp (1 / (d : ℝ))
    linarith
  have hpow : (1 + 1 / (d : ℝ)) ^ d ≤ (Real.exp (1 / (d : ℝ))) ^ d :=
    pow_le_pow_left₀ (by positivity) h1 d
  have hexp_pow : (Real.exp (1 / (d : ℝ))) ^ d = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [ne_of_gt hd_pos]
  rw [hexp_pow] at hpow
  have hfrac : 1 - 1 / ((d : ℝ) + 1) = (1 + 1 / (d : ℝ))⁻¹ := by
    field_simp [ne_of_gt hd_pos, ne_of_gt hd1_pos]
    ring
  rw [hfrac, inv_pow]
  exact inv_anti₀ (by positivity) hpow

/-- **Symmetric Lovász Local Lemma (1975 — Classic Exponential Threshold)**:
    If every bad event `B i` has `P(B i) ≤ p`, is mutually independent of all but
    at most `d` other events (`(Γ i).card ≤ d`), and `Real.exp 1 * p * (d + 1) ≤ 1`,
    then `∃ ω : Ω, ∀ i : Fin n, ω ∉ B i`. -/
theorem lovasz_local_lemma_symmetric {n : ℕ} {w : Ω → ℝ}
    (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    {B : Fin n → Finset Ω} {Γ : Fin n → Finset (Fin n)} {p : ℝ} {d : ℕ}
    (hp : ∀ i, prob w (B i) ≤ p)
    (hdeg : ∀ i, (Γ i).card ≤ d)
    (hindep : ∀ i, MutuallyIndep w (B i) B (Finset.univ \ insert i (Γ i)))
    (hcond : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1) :
    ∃ ω : Ω, ∀ i : Fin n, ω ∉ B i := by
  by_cases hd0 : d = 0
  · subst hd0
    have hexp_gt1 : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have hp_lt1 : p < 1 := by
      simp only [Nat.cast_zero, zero_add, mul_one] at hcond
      have hp_nn : 0 ≤ p ∨ p < 0 := le_or_gt 0 p
      rcases hp_nn with hnn | hneg
      · nlinarith
      · linarith
    let x : Fin n → ℝ := fun _ => max p 0
    have hx0 : ∀ i, 0 ≤ x i := fun _ => le_max_right p 0
    have hx1 : ∀ i, x i < 1 := fun _ => max_lt hp_lt1 zero_lt_one
    have hbound : ∀ i, prob w (B i) ≤ x i * ∏ j ∈ Γ i, (1 - x j) := by
      intro i
      have hGe : Γ i = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hdeg i))
      rw [hGe, Finset.prod_empty, mul_one]
      exact le_trans (hp i) (le_max_left p 0)
    exact (lovasz_local_lemma_asymmetric hw_nn hw_sum hx0 hx1 hindep hbound).2.2
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    let x : Fin n → ℝ := fun _ => 1 / ((d : ℝ) + 1)
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hx0 : ∀ i, 0 ≤ x i := fun _ => by dsimp only [x]; positivity
    have hx1 : ∀ i, x i < 1 := fun _ => by
      dsimp only [x]
      rw [div_lt_one hd1_pos]
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      linarith
    have hbound : ∀ i, prob w (B i) ≤ x i * ∏ j ∈ Γ i, (1 - x j) := by
      intro i
      have hprod_eq : ∏ j ∈ Γ i, (1 - x j) = (1 - 1 / ((d : ℝ) + 1)) ^ (Γ i).card := by
        simp [x]
      have hbase_pos : 0 ≤ 1 - 1 / ((d : ℝ) + 1) := by linarith [hx1 i]
      have hbase_le1 : 1 - 1 / ((d : ℝ) + 1) ≤ 1 := by linarith [hx0 i]
      have hpow_ge : (1 - 1 / ((d : ℝ) + 1)) ^ d ≤ (1 - 1 / ((d : ℝ) + 1)) ^ (Γ i).card :=
        pow_le_pow_of_le_one hbase_pos hbase_le1 (hdeg i)
      have hexp_bound := inv_exp_le_one_sub_inv_pow d hd1
      have hp_le : p ≤ (1 / ((d : ℝ) + 1)) * (Real.exp 1)⁻¹ := by
        have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hd1_pos, ← one_div, le_div_iff₀ hexp_pos]
        linarith
      rw [hprod_eq]
      calc prob w (B i) ≤ p := hp i
        _ ≤ (1 / ((d : ℝ) + 1)) * (Real.exp 1)⁻¹ := hp_le
        _ ≤ (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)) ^ d :=
            mul_le_mul_of_nonneg_left hexp_bound (hx0 i)
        _ ≤ (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)) ^ (Γ i).card :=
            mul_le_mul_of_nonneg_left hpow_ge (hx0 i)
    exact (lovasz_local_lemma_asymmetric hw_nn hw_sum hx0 hx1 hindep hbound).2.2

/-- **Symmetric Lovász Local Lemma (`4 * p * d ≤ 1` Form)**:
    When `d ≥ 1` and `4 * p * d ≤ 1`, setting `x i = 1 / (2 * d)` directly avoids all bad events. -/
theorem lovasz_local_lemma_four {n : ℕ} {w : Ω → ℝ}
    (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    {B : Fin n → Finset Ω} {Γ : Fin n → Finset (Fin n)} {p : ℝ} {d : ℕ}
    (hd : 1 ≤ d)
    (hp : ∀ i, prob w (B i) ≤ p)
    (hdeg : ∀ i, (Γ i).card ≤ d)
    (hindep : ∀ i, MutuallyIndep w (B i) B (Finset.univ \ insert i (Γ i)))
    (hcond : 4 * p * (d : ℝ) ≤ 1) :
    ∃ ω : Ω, ∀ i : Fin n, ω ∉ B i := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let x : Fin n → ℝ := fun _ => 1 / (2 * (d : ℝ))
  have hx0 : ∀ i, 0 ≤ x i := fun _ => by dsimp only [x]; positivity
  have hx1 : ∀ i, x i < 1 := fun _ => by
    dsimp only [x]
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hbern : (1 : ℝ) / 2 ≤ (1 - 1 / (2 * (d : ℝ))) ^ d := by
    -- Bernoulli's inequality: `(1 - t)^d ≥ 1 - d * t` for `0 ≤ t ≤ 1`!
    have haux : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 → 1 - (k : ℝ) * t ≤ (1 - t) ^ k := by
      intro k t ht0 ht1
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.cast_succ]
        have h1 : 0 ≤ 1 - t := by linarith
        have h2 : (1 - (k : ℝ) * t) * (1 - t) ≤ (1 - t) ^ k * (1 - t) :=
          mul_le_mul_of_nonneg_right ih h1
        have h3 : 0 ≤ (k : ℝ) * t * t := by positivity
        nlinarith
    have ht1 : 1 / (2 * (d : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have h' := haux d (1 / (2 * (d : ℝ))) (by positivity) ht1
    have hmul : (d : ℝ) * (1 / (2 * (d : ℝ))) = 1 / 2 := by
      field_simp [ne_of_gt hd_pos]
    linarith
  have hbound : ∀ i, prob w (B i) ≤ x i * ∏ j ∈ Γ i, (1 - x j) := by
    intro i
    have hprod_eq : ∏ j ∈ Γ i, (1 - x j) = (1 - 1 / (2 * (d : ℝ))) ^ (Γ i).card := by simp [x]
    have hpow_ge : (1 - 1 / (2 * (d : ℝ))) ^ d ≤ (1 - 1 / (2 * (d : ℝ))) ^ (Γ i).card :=
      pow_le_pow_of_le_one (by linarith [hx1 i]) (by linarith [hx0 i]) (hdeg i)
    have hp_le : p ≤ (1 / (2 * (d : ℝ))) * (1 / 2) := by
      rw [div_mul_div_comm, one_mul, le_div_iff₀ (by positivity)]
      linarith
    rw [hprod_eq]
    calc prob w (B i) ≤ p := hp i
      _ ≤ (1 / (2 * (d : ℝ))) * (1 / 2) := hp_le
      _ ≤ (1 / (2 * (d : ℝ))) * (1 - 1 / (2 * (d : ℝ))) ^ d :=
          mul_le_mul_of_nonneg_left hbern (hx0 i)
      _ ≤ (1 / (2 * (d : ℝ))) * (1 - 1 / (2 * (d : ℝ))) ^ (Γ i).card :=
          mul_le_mul_of_nonneg_left hpow_ge (hx0 i)
  exact (lovasz_local_lemma_asymmetric hw_nn hw_sum hx0 hx1 hindep hbound).2.2

end DiscreteProb

/-! ### Part 4: Product-Space Independence & Combinatorial Applications (k-SAT & Hypergraphs) -/

/-- Under the uniform distribution on Boolean assignments `Fin m → Bool`, any two events
    depending on disjoint variable subsets `V₁, V₂ ⊆ Fin m` are independent! -/
private lemma uniform_bool_indep_disjoint {m : ℕ}
    {V₁ V₂ : Finset (Fin m)} (hdisj : Disjoint V₁ V₂)
    {P₁ P₂ : (Fin m → Bool) → Prop} [DecidablePred P₁] [DecidablePred P₂]
    (hP₁ : ∀ f g : Fin m → Bool, (∀ v ∈ V₁, f v = g v) → (P₁ f ↔ P₁ g))
    (hP₂ : ∀ f g : Fin m → Bool, (∀ v ∈ V₂, f v = g v) → (P₂ f ↔ P₂ g)) :
    let w : (Fin m → Bool) → ℝ := fun _ => (1 : ℝ) / (2 : ℝ) ^ m
    prob w (Finset.univ.filter fun f => P₁ f ∧ P₂ f) =
      prob w (Finset.univ.filter P₁) * prob w (Finset.univ.filter P₂) := by
  classical
  -- Count assignments by pairing `f` with its restrictions to `V₁` and `V₁ᶜ`!
  -- Bijection `(Fin m → Bool) ≃ ({v // v ∈ V₁} → Bool) × ({v // v ∉ V₁} → Bool)`:
  let split : (Fin m → Bool) ≃ (({v : Fin m // v ∈ V₁} → Bool) × ({v : Fin m // v ∉ V₁} → Bool)) :=
    { toFun := fun f => (fun v => f v.1, fun v => f v.1)
      invFun := fun p v => if hv : v ∈ V₁ then p.1 ⟨v, hv⟩ else p.2 ⟨v, hv⟩
      left_inv := fun f => by funext v; by_cases hv : v ∈ V₁ <;> simp [hv]
      right_inv := fun ⟨p₁, p₂⟩ => by
        ext ⟨v, hv⟩
        · simp [hv]
        · simp [hv] }
  let Q₁ : ({v : Fin m // v ∈ V₁} → Bool) → Prop :=
    fun p₁ => P₁ (split.symm (p₁, fun _ => false))
  let Q₂ : ({v : Fin m // v ∉ V₁} → Bool) → Prop :=
    fun p₂ => P₂ (split.symm (fun _ => false, p₂))
  have hQ₁_iff : ∀ f : Fin m → Bool, P₁ f ↔ Q₁ (split f).1 := fun f => by
    apply hP₁
    intro v hv
    simp [split, hv]
  have hQ₂_iff : ∀ f : Fin m → Bool, P₂ f ↔ Q₂ (split f).2 := fun f => by
    apply hP₂
    intro v hv
    have hv1 : v ∉ V₁ := Finset.disjoint_right.mp hdisj hv
    simp [split, hv1]
  let S₁ : Finset ({v : Fin m // v ∈ V₁} → Bool) := Finset.univ.filter Q₁
  let S₂ : Finset ({v : Fin m // v ∉ V₁} → Bool) := Finset.univ.filter Q₂
  have hcard12 : (Finset.univ.filter fun f => P₁ f ∧ P₂ f).card = S₁.card * S₂.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun f _ => split f) ?_ ?_ ?_
    · intro f hf
      have h := (Finset.mem_filter.mp hf).2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ₁_iff f).mp h.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ₂_iff f).mp h.2⟩⟩
    · intro f₁ _ f₂ _ heq; exact split.injective heq
    · intro p hp
      refine ⟨split.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, split.apply_symm_apply p⟩
      · exact (hQ₁_iff _).mpr (by rw [split.apply_symm_apply]; exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2)
      · exact (hQ₂_iff _).mpr (by rw [split.apply_symm_apply]; exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2)
  have hcard1 : (Finset.univ.filter P₁).card = S₁.card * Fintype.card ({v : Fin m // v ∉ V₁} → Bool) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun f _ => split f) ?_ ?_ ?_
    · intro f hf
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ₁_iff f).mp (Finset.mem_filter.mp hf).2⟩,
         Finset.mem_univ _⟩
    · intro f₁ _ f₂ _ heq; exact split.injective heq
    · intro p hp
      refine ⟨split.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, split.apply_symm_apply p⟩
      exact (hQ₁_iff _).mpr (by rw [split.apply_symm_apply]; exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2)
  have hcard2 : (Finset.univ.filter P₂).card = Fintype.card ({v : Fin m // v ∈ V₁} → Bool) * S₂.card := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun f _ => split f) ?_ ?_ ?_
    · intro f hf
      exact Finset.mem_product.mpr
        ⟨Finset.mem_univ _,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ₂_iff f).mp (Finset.mem_filter.mp hf).2⟩⟩
    · intro f₁ _ f₂ _ heq; exact split.injective heq
    · intro p hp
      refine ⟨split.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, split.apply_symm_apply p⟩
      exact (hQ₂_iff _).mpr (by rw [split.apply_symm_apply]; exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2)
  let c1 : ℕ := Fintype.card ({v : Fin m // v ∈ V₁} → Bool)
  let c2 : ℕ := Fintype.card ({v : Fin m // v ∉ V₁} → Bool)
  have htot : c1 * c2 = 2 ^ m := by
    have h1 : Fintype.card (Fin m → Bool) = c1 * c2 := by
      simpa only [c1, c2, Fintype.card_prod] using Fintype.card_congr split
    have h2 : Fintype.card (Fin m → Bool) = 2 ^ m := by
      simp [Fintype.card_pi, Fintype.card_bool]
    omega
  -- Evaluate probabilities as `card / 2^m`!
  dsimp only
  simp only [prob, Finset.sum_const, nsmul_eq_mul]
  rw [hcard12, hcard1, hcard2]
  change (((S₁.card * S₂.card : ℕ) : ℝ)) * (1 / (2 : ℝ) ^ m) =
      (((S₁.card * c2 : ℕ) : ℝ)) * (1 / (2 : ℝ) ^ m) * ((((c1 * S₂.card : ℕ) : ℝ)) * (1 / (2 : ℝ) ^ m))
  have h2m_ne : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  have htotR : (c1 : ℝ) * (c2 : ℝ) = (2 : ℝ) ^ m := by exact_mod_cast htot
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  have hL : (S₁.card : ℝ) * (S₂.card : ℝ) * (1 / (2 : ℝ) ^ m) =
      (S₁.card : ℝ) * (S₂.card : ℝ) * (2 : ℝ) ^ m / ((2 : ℝ) ^ m * (2 : ℝ) ^ m) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    have hc : (2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ = 1 := mul_inv_cancel₀ h2m_ne
    calc (S₁.card : ℝ) * (S₂.card : ℝ) * (1 * ((2 : ℝ) ^ m)⁻¹)
        = (S₁.card : ℝ) * (S₂.card : ℝ) * ((2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹) * ((2 : ℝ) ^ m)⁻¹ := by rw [hc]; ring
      _ = (S₁.card : ℝ) * (S₂.card : ℝ) * (2 : ℝ) ^ m * (((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹) := by ring
  rw [hL, ← htotR]
  ring

/-- Exact cardinality of Boolean assignments matching a specified pattern on `V₁ : Finset (Fin m)`. -/
private lemma card_agree_on_finset {m : ℕ} (V₁ : Finset (Fin m)) (target : Fin m → Bool) :
    (Finset.univ.filter fun f : Fin m → Bool => ∀ v ∈ V₁, f v = target v).card * 2 ^ V₁.card = 2 ^ m := by
  classical
  let split : (Fin m → Bool) ≃ (({v : Fin m // v ∈ V₁} → Bool) × ({v : Fin m // v ∉ V₁} → Bool)) :=
    { toFun := fun f => (fun v => f v.1, fun v => f v.1)
      invFun := fun p v => if hv : v ∈ V₁ then p.1 ⟨v, hv⟩ else p.2 ⟨v, hv⟩
      left_inv := fun f => by funext v; by_cases hv : v ∈ V₁ <;> simp [hv]
      right_inv := fun ⟨p₁, p₂⟩ => by
        ext ⟨v, hv⟩
        · simp [hv]
        · simp [hv] }
  have hcard : (Finset.univ.filter fun f : Fin m → Bool => ∀ v ∈ V₁, f v = target v).card =
      Fintype.card ({v : Fin m // v ∉ V₁} → Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun f _ => (split f).2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ hf₁ f₂ hf₂ heq
      have h1 := (Finset.mem_filter.mp hf₁).2
      have h2 := (Finset.mem_filter.mp hf₂).2
      funext v
      by_cases hv : v ∈ V₁
      · exact (h1 v hv).trans (h2 v hv).symm
      · exact congrFun heq ⟨v, hv⟩
    · intro p₂ _
      refine ⟨split.symm (fun v => target v.1, p₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro v hv; simp [split, hv]
      · funext ⟨v, hv⟩; simp [split, hv]
  have h1 : Fintype.card (Fin m → Bool) =
      Fintype.card ({v : Fin m // v ∈ V₁} → Bool) * Fintype.card ({v : Fin m // v ∉ V₁} → Bool) := by
    simpa only [Fintype.card_prod] using Fintype.card_congr split
  have h2 : Fintype.card (Fin m → Bool) = 2 ^ m := by simp [Fintype.card_pi, Fintype.card_bool]
  have hV₁ : Fintype.card ({v : Fin m // v ∈ V₁} → Bool) = 2 ^ V₁.card := by simp
  rw [hcard, ← hV₁, mul_comm, ← h1, h2]

/-- **Application 1 — k-SAT Lovász Local Lemma**:
    Consider a `k`-CNF formula on `m` Boolean variables with `n` clauses, where clause `i`
    involves a `k`-element variable set `vars i` (`(vars i).card = k`) and forbidden truth
    pattern `bad i : Fin m → Bool` (clause `i` is falsified iff `∀ v ∈ vars i, f v = bad i v`).
    If every clause shares variables with at most `d` other clauses and
    `Real.exp 1 * ((d : ℝ) + 1) ≤ (2 : ℝ) ^ k`, then the formula IS SATISFIABLE! -/
theorem k_sat_lovasz_local_lemma {m n k d : ℕ}
    (vars : Fin n → Finset (Fin m)) (bad : Fin n → Fin m → Bool)
    (hcard : ∀ i, (vars i).card = k)
    (hdeg : ∀ i, (Finset.univ.filter fun j : Fin n => j ≠ i ∧ ¬ Disjoint (vars i) (vars j)).card ≤ d)
    (hcond : Real.exp 1 * ((d : ℝ) + 1) ≤ (2 : ℝ) ^ k) :
    ∃ assign : Fin m → Bool, ∀ i : Fin n, ∃ v ∈ vars i, assign v ≠ bad i v := by
  classical
  let w : (Fin m → Bool) → ℝ := fun _ => (1 : ℝ) / (2 : ℝ) ^ m
  have hw_nn : ∀ f, 0 ≤ w f := fun _ => by dsimp only [w]; positivity
  have hw_sum : ∑ f : Fin m → Bool, w f = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
    have h2m : ((2 : ℝ) ^ m) ≠ 0 := by positivity
    push_cast
    field_simp [h2m]
  let B : Fin n → Finset (Fin m → Bool) := fun i =>
    Finset.univ.filter fun f => ∀ v ∈ vars i, f v = bad i v
  let Γ : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter fun j => j ≠ i ∧ ¬ Disjoint (vars i) (vars j)
  have hp : ∀ i, prob w (B i) ≤ 1 / (2 : ℝ) ^ k := by
    intro i
    have hc := card_agree_on_finset (vars i) (bad i)
    rw [hcard i] at hc
    have hcR : ((B i).card : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ m := by exact_mod_cast hc
    dsimp only [prob, w]
    rw [Finset.sum_const, nsmul_eq_mul]
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have heq : ((B i).card : ℝ) * (1 / (2 : ℝ) ^ m) = 1 / (2 : ℝ) ^ k := by
      field_simp [ne_of_gt h2m, ne_of_gt h2k]
      linarith
    exact le_of_eq heq
  have hindep : ∀ i, MutuallyIndep w (B i) B (Finset.univ \ insert i (Γ i)) := by
    intro i T hT
    let V₂ : Finset (Fin m) := T.biUnion vars
    have hdisj : Disjoint (vars i) V₂ := by
      rw [Finset.disjoint_biUnion_right]
      intro j hjT
      have hj := Finset.mem_sdiff.mp (hT hjT)
      have hjne : j ≠ i := fun h => hj.2 (h ▸ Finset.mem_insert_self i (Γ i))
      by_contra hnd
      exact hj.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne, hnd⟩))
    have hEq_inter : B i ∩ avoid B T =
        Finset.univ.filter fun f => (∀ v ∈ vars i, f v = bad i v) ∧ (∀ j ∈ T, f ∉ B j) := by
      ext f; simp [B, avoid]
    have hEq_avoid : avoid B T = Finset.univ.filter fun f => ∀ j ∈ T, f ∉ B j := rfl
    rw [hEq_inter, hEq_avoid]
    exact uniform_bool_indep_disjoint hdisj
      (fun f g hfg => forall₂_congr fun v hv => by rw [hfg v hv])
      (fun f g hfg => forall₂_congr fun j hj => by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact not_congr (forall₂_congr fun v hv => by
          rw [hfg v (Finset.mem_biUnion.mpr ⟨j, hj, hv⟩)]))
  have hlll_cond : Real.exp 1 * (1 / (2 : ℝ) ^ k) * ((d : ℝ) + 1) ≤ 1 := by
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [mul_div_assoc', mul_one, div_mul_eq_mul_div, div_le_one h2k]
    exact hcond
  obtain ⟨assign, hassign⟩ := lovasz_local_lemma_symmetric hw_nn hw_sum hp hdeg hindep hlll_cond
  refine ⟨assign, fun i => ?_⟩
  have hni := hassign i
  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hni
  obtain ⟨v, hv, hne⟩ := hni
  exact ⟨v, hv, hne⟩

/-- **Application 2 — Hypergraph 2-Coloring (Property B via Lovász Local Lemma)**:
    Every `k`-uniform hypergraph (`1 ≤ k`) on `m` vertices with `n` edges (`(edges i).card = k`)
    in which each edge intersects at most `d` other edges and
    `Real.exp 1 * ((d : ℝ) + 1) ≤ (2 : ℝ) ^ (k - 1)` admits a proper 2-coloring
    (every hyperedge contains vertices of BOTH colors `true` and `false`)! -/
theorem hypergraph_two_coloring_lll {m n k d : ℕ} (hk : 1 ≤ k)
    (edges : Fin n → Finset (Fin m))
    (hcard : ∀ i, (edges i).card = k)
    (hdeg : ∀ i, (Finset.univ.filter fun j : Fin n => j ≠ i ∧ ¬ Disjoint (edges i) (edges j)).card ≤ d)
    (hcond : Real.exp 1 * ((d : ℝ) + 1) ≤ (2 : ℝ) ^ (k - 1)) :
    ∃ col : Fin m → Bool, ∀ i : Fin n,
      (∃ u ∈ edges i, col u = true) ∧ (∃ v ∈ edges i, col v = false) := by
  classical
  let w : (Fin m → Bool) → ℝ := fun _ => (1 : ℝ) / (2 : ℝ) ^ m
  have hw_nn : ∀ f, 0 ≤ w f := fun _ => by dsimp only [w]; positivity
  have hw_sum : ∑ f : Fin m → Bool, w f = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
    have h2m : ((2 : ℝ) ^ m) ≠ 0 := by positivity
    push_cast
    field_simp [h2m]
  let B : Fin n → Finset (Fin m → Bool) := fun i =>
    Finset.univ.filter fun f => (∀ v ∈ edges i, f v = true) ∨ (∀ v ∈ edges i, f v = false)
  let Γ : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter fun j => j ≠ i ∧ ¬ Disjoint (edges i) (edges j)
  have hp : ∀ i, prob w (B i) ≤ 1 / (2 : ℝ) ^ (k - 1) := by
    intro i
    let Btrue := Finset.univ.filter fun f : Fin m → Bool => ∀ v ∈ edges i, f v = true
    let Bfalse := Finset.univ.filter fun f : Fin m → Bool => ∀ v ∈ edges i, f v = false
    have hBsub : B i ⊆ Btrue ∪ Bfalse := by
      intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ht | hfa
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, ht⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfa⟩)
    have hcard_le : (B i).card ≤ Btrue.card + Bfalse.card :=
      le_trans (Finset.card_le_card hBsub) (Finset.card_union_le _ _)
    have hct := card_agree_on_finset (edges i) (fun _ => true)
    have hcf := card_agree_on_finset (edges i) (fun _ => false)
    rw [hcard i] at hct hcf
    have hctR : (Btrue.card : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ m := by exact_mod_cast hct
    have hcfR : (Bfalse.card : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ m := by exact_mod_cast hcf
    have hpow_split : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, pow_succ]
      ring
    have hle_R : ((B i).card : ℝ) ≤ (Btrue.card : ℝ) + (Bfalse.card : ℝ) := by exact_mod_cast hcard_le
    dsimp only [prob, w]
    rw [Finset.sum_const, nsmul_eq_mul]
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h2k1 : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
    have hsum_eq : ((Btrue.card : ℝ) + (Bfalse.card : ℝ)) * (1 / (2 : ℝ) ^ m) = 1 / (2 : ℝ) ^ (k - 1) := by
      rw [hpow_split] at hctR hcfR
      field_simp [ne_of_gt h2m, ne_of_gt h2k1]
      linarith
    calc ((B i).card : ℝ) * (1 / (2 : ℝ) ^ m)
        ≤ ((Btrue.card : ℝ) + (Bfalse.card : ℝ)) * (1 / (2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_right hle_R (by positivity)
      _ = 1 / (2 : ℝ) ^ (k - 1) := hsum_eq
  have hindep : ∀ i, MutuallyIndep w (B i) B (Finset.univ \ insert i (Γ i)) := by
    intro i T hT
    let V₂ : Finset (Fin m) := T.biUnion edges
    have hdisj : Disjoint (edges i) V₂ := by
      rw [Finset.disjoint_biUnion_right]
      intro j hjT
      have hj := Finset.mem_sdiff.mp (hT hjT)
      have hjne : j ≠ i := fun h => hj.2 (h ▸ Finset.mem_insert_self i (Γ i))
      by_contra hnd
      exact hj.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne, hnd⟩))
    have hEq_inter : B i ∩ avoid B T =
        Finset.univ.filter fun f =>
          ((∀ v ∈ edges i, f v = true) ∨ (∀ v ∈ edges i, f v = false)) ∧ (∀ j ∈ T, f ∉ B j) := by
      ext f; simp [B, avoid]
    have hEq_avoid : avoid B T = Finset.univ.filter fun f => ∀ j ∈ T, f ∉ B j := rfl
    rw [hEq_inter, hEq_avoid]
    exact uniform_bool_indep_disjoint hdisj
      (fun f g hfg => or_congr
        (forall₂_congr fun v hv => by rw [hfg v hv])
        (forall₂_congr fun v hv => by rw [hfg v hv]))
      (fun f g hfg => forall₂_congr fun j hj => by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact not_congr (or_congr
          (forall₂_congr fun v hv => by rw [hfg v (Finset.mem_biUnion.mpr ⟨j, hj, hv⟩)])
          (forall₂_congr fun v hv => by rw [hfg v (Finset.mem_biUnion.mpr ⟨j, hj, hv⟩)])))
  have hlll_cond : Real.exp 1 * (1 / (2 : ℝ) ^ (k - 1)) * ((d : ℝ) + 1) ≤ 1 := by
    have h2k1 : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
    rw [mul_div_assoc', mul_one, div_mul_eq_mul_div, div_le_one h2k1]
    exact hcond
  obtain ⟨col, hcol⟩ := lovasz_local_lemma_symmetric hw_nn hw_sum hp hdeg hindep hlll_cond
  refine ⟨col, fun i => ?_⟩
  have hni := hcol i
  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_forall] at hni
  rcases hni with ⟨⟨v, hv, hvf⟩, ⟨u, hu, hut⟩⟩
  refine ⟨⟨u, hu, ?_⟩, ⟨v, hv, ?_⟩⟩
  · cases hcu : col u <;> simp_all
  · cases hcv : col v <;> simp_all

end LovaszLocalLemma
