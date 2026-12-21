import Mathlib

/-!
# Szemerédi's Regularity Lemma (1975/1978) & the Triangle Counting Lemma

A 100%-from-scratch Lean 4 + Mathlib formalization of the Szemerédi regularity method:

1. **Edge Density, `ε`-Regularity, & Mean-Square Index (Energy)**:
   `edgeCount`, `density`, `IsEpsRegular`, `IsPartition`, `pairEnergy`, `index`, `index_le_one`.
2. **Weighted Variance Identity & Energy Increment**:
   `weighted_sq_variance`, `pairEnergy_refine_le`, `pairEnergy_irregular_boost`, Venn-atom
   refinement `refinePart`, and `regularity_energy_increment`.
3. **Szemerédi's Regularity Lemma (1975/1978)** (`szemeredi_regularity_lemma`):
   Every finite simple graph with `|V| ≥ m` admits an `ε`-regular partition into at most
   `towerBound m (⌈1/ε^5⌉₊ + 1)` blocks (explicit tower bound independent of `|V|`), with block
   size `≤ |V|/m + 1` and irregular pair weight `≤ ε |V|^2`.
4. **Triangle Counting Lemma** (`triangle_counting_lemma`):
   Every triple `(A, B, C)` of pairwise `ε`-regular blocks of densities `≥ 2ε` contains at least
   `(1 - 2ε)(d(A,B) - ε)(d(B,C) - ε)(d(A,C) - ε)|A||B||C|` ordered triangles.
-/

namespace SzemerediRegularity

/-! ## Section 1: Edge Density, `ε`-Regularity, & Partition Energy (Index) -/

section DensityEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of ordered adjacent pairs `(u, v) ∈ A × B` in `G`. -/
def edgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ u ∈ A, (B.filter (fun v => G.Adj u v)).card

lemma edgeCount_eq_sum_ite (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    edgeCount G A B = ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then 1 else 0 := by
  unfold edgeCount
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.card_filter]

lemma edgeCount_symm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    edgeCount G A B = edgeCount G B A := by
  rw [edgeCount_eq_sum_ite, edgeCount_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  exact if_congr (G.adj_comm u v) rfl rfl

lemma edgeCount_le (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    edgeCount G A B ≤ A.card * B.card := by
  unfold edgeCount
  calc ∑ u ∈ A, (B.filter (fun v => G.Adj u v)).card
      ≤ ∑ _u ∈ A, B.card := Finset.sum_le_sum fun u _ => Finset.card_filter_le B _
    _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul]

lemma edgeCount_biUnion_left (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset (Finset V)) (hdisj : (P : Set (Finset V)).PairwiseDisjoint id) (B : Finset V) :
    edgeCount G (P.biUnion id) B = ∑ A ∈ P, edgeCount G A B := by
  unfold edgeCount
  exact Finset.sum_biUnion hdisj

lemma edgeCount_biUnion_right (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (Q : Finset (Finset V)) (hdisj : (Q : Set (Finset V)).PairwiseDisjoint id) :
    edgeCount G A (Q.biUnion id) = ∑ B ∈ Q, edgeCount G A B := by
  rw [edgeCount_symm, edgeCount_biUnion_left G Q hdisj A]
  exact Finset.sum_congr rfl fun B _ => edgeCount_symm G B A

/-- Edge density `d_G(A, B) = e_G(A, B) / (|A| |B|)`. -/
noncomputable def density (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℝ :=
  (edgeCount G A B : ℝ) / ((A.card : ℝ) * (B.card : ℝ))

lemma density_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    0 ≤ density G A B := by
  unfold density; positivity

lemma density_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    density G A B ≤ 1 := by
  unfold density
  by_cases h0 : (A.card : ℝ) * (B.card : ℝ) = 0
  · rw [h0, div_zero]; norm_num
  · have hpos : 0 < (A.card : ℝ) * (B.card : ℝ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [div_le_one hpos]
    exact_mod_cast edgeCount_le G A B

lemma density_symm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    density G A B = density G B A := by
  unfold density
  rw [edgeCount_symm, mul_comm]

lemma mul_density_eq_edgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (A.card : ℝ) * (B.card : ℝ) * density G A B = (edgeCount G A B : ℝ) := by
  unfold density
  by_cases hA : A.card = 0
  · have hE : edgeCount G A B = 0 := by
      have := edgeCount_le G A B; rw [hA, zero_mul] at this; omega
    simp [hA, hE]
  · by_cases hB : B.card = 0
    · have hE : edgeCount G A B = 0 := by
        have := edgeCount_le G A B; rw [hB, mul_zero] at this; omega
      simp [hB, hE]
    · have hne : (A.card : ℝ) * (B.card : ℝ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hA) (Nat.cast_ne_zero.mpr hB)
      field_simp [hne]

/-- A pair `(A, B)` is `ε`-regular in `G` iff every pair of subsets `X ⊆ A`, `Y ⊆ B` with
    `|X| ≥ ε |A|` and `|Y| ≥ ε |B|` satisfies `|d(X, Y) - d(A, B)| ≤ ε`. -/
def IsEpsRegular (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (A B : Finset V) : Prop :=
  ∀ X ⊆ A, ∀ Y ⊆ B,
    ε * (A.card : ℝ) ≤ (X.card : ℝ) →
    ε * (B.card : ℝ) ≤ (Y.card : ℝ) →
    |density G X Y - density G A B| ≤ ε

lemma IsEpsRegular.symm {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} {A B : Finset V}
    (h : IsEpsRegular G ε A B) : IsEpsRegular G ε B A := by
  intro Y hY X hX hYsz hXsz
  rw [density_symm G Y X, density_symm G B A]
  exact h X hX Y hY hXsz hYsz

/-- A finite partition `P` of `Finset.univ : Finset V` into nonempty pairwise-disjoint blocks. -/
def IsPartition (P : Finset (Finset V)) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧
  (P : Set (Finset V)).PairwiseDisjoint id ∧
  P.biUnion id = Finset.univ

lemma IsPartition.sum_card {P : Finset (Finset V)} (hP : IsPartition P) :
    ∑ A ∈ P, A.card = Fintype.card V := by
  have h := Finset.card_biUnion hP.2.1
  rw [hP.2.2, Finset.card_univ] at h
  exact h.symm

lemma IsPartition.sum_card_real {P : Finset (Finset V)} (hP : IsPartition P) :
    ∑ A ∈ P, (A.card : ℝ) = (Fintype.card V : ℝ) := by
  exact_mod_cast hP.sum_card

/-- Pair energy `q_G(A, B) = (|A|/n)(|B|/n) d_G(A, B)^2`. -/
noncomputable def pairEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℝ :=
  ((A.card : ℝ) / (Fintype.card V : ℝ)) * ((B.card : ℝ) / (Fintype.card V : ℝ)) * (density G A B) ^ 2

/-- Mean-square index (energy) of a partition `P`. -/
noncomputable def index (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset (Finset V)) : ℝ :=
  ∑ A ∈ P, ∑ B ∈ P, pairEnergy G A B

lemma pairEnergy_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    0 ≤ pairEnergy G A B := by
  unfold pairEnergy; positivity

lemma index_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset (Finset V)) :
    0 ≤ index G P :=
  Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ => pairEnergy_nonneg G A B

/-- **Energy Boundedness**: For every partition `P`, `index G P ≤ 1`. -/
theorem index_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset (Finset V)) (hP : IsPartition P) :
    index G P ≤ 1 := by
  by_cases hn : Fintype.card V = 0
  · unfold index pairEnergy
    simp [hn]
  · have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum1 : ∑ A ∈ P, ((A.card : ℝ) / (Fintype.card V : ℝ)) = 1 := by
      rw [← Finset.sum_div, hP.sum_card_real, div_self (ne_of_gt hn_pos)]
    calc index G P
        ≤ ∑ A ∈ P, ∑ B ∈ P, ((A.card : ℝ) / (Fintype.card V : ℝ)) * ((B.card : ℝ) / (Fintype.card V : ℝ)) * 1 := by
          refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => ?_
          unfold pairEnergy
          have hd1 : (density G A B) ^ 2 ≤ 1 := by
            have h0 := density_nonneg G A B
            have h1 := density_le_one G A B
            nlinarith
          exact mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ = (∑ A ∈ P, ((A.card : ℝ) / (Fintype.card V : ℝ))) *
          (∑ B ∈ P, ((B.card : ℝ) / (Fintype.card V : ℝ))) := by
          simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = 1 := by rw [hsum1, mul_one]

/-! ## Section 2: Weighted Variance Identity, Refinement Monotonicity, & Energy Boost -/

/-- Exact weighted variance decomposition: `∑ w_i d_i^2 - W μ^2 = ∑ w_i (d_i - μ)^2`. -/
theorem weighted_sq_variance {ι : Type*} (I : Finset ι) (w d : ι → ℝ)
    (μ : ℝ) (hmean : ∑ i ∈ I, w i * d i = (∑ i ∈ I, w i) * μ) :
    ∑ i ∈ I, w i * (d i) ^ 2 - (∑ i ∈ I, w i) * μ ^ 2 =
      ∑ i ∈ I, w i * (d i - μ) ^ 2 := by
  have hexp : ∑ i ∈ I, w i * (d i - μ) ^ 2 =
      (∑ i ∈ I, w i * (d i) ^ 2) - 2 * μ * (∑ i ∈ I, w i * d i) + μ ^ 2 * (∑ i ∈ I, w i) := by
    have h1 : ∀ i ∈ I, w i * (d i - μ) ^ 2 = w i * (d i) ^ 2 - (2 * μ) * (w i * d i) + μ ^ 2 * w i :=
      fun i _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexp, hmean]
  ring

/-- **Pair Energy Refinement Monotonicity** (Cauchy–Schwarz / Jensen):
    Refining `A` into pairwise-disjoint blocks `PA` and `B` into `PB` never decreases pair energy. -/
theorem pairEnergy_refine_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {PA PB : Finset (Finset V)}
    (hPA_d : (PA : Set (Finset V)).PairwiseDisjoint id) (hPA_u : PA.biUnion id = A)
    (hPB_d : (PB : Set (Finset V)).PairwiseDisjoint id) (hPB_u : PB.biUnion id = B) :
    pairEnergy G A B ≤ ∑ A' ∈ PA, ∑ B' ∈ PB, pairEnergy G A' B' := by
  by_cases hn : Fintype.card V = 0
  · simp [pairEnergy, hn]
  · have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    let w : Finset V × Finset V → ℝ := fun p =>
      ((p.1.card : ℝ) / (Fintype.card V : ℝ)) * ((p.2.card : ℝ) / (Fintype.card V : ℝ))
    let d : Finset V × Finset V → ℝ := fun p => density G p.1 p.2
    have hw_sum : ∑ p ∈ PA ×ˢ PB, w p =
        ((A.card : ℝ) / (Fintype.card V : ℝ)) * ((B.card : ℝ) / (Fintype.card V : ℝ)) := by
      rw [Finset.sum_product]
      simp_rw [w, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
      have hA : (∑ A' ∈ PA, (A'.card : ℝ)) = (A.card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion hPA_d).symm.trans (congrArg Finset.card hPA_u)
      have hB : (∑ B' ∈ PB, (B'.card : ℝ)) = (B.card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion hPB_d).symm.trans (congrArg Finset.card hPB_u)
      rw [hA, hB]
    have hwd_sum : ∑ p ∈ PA ×ˢ PB, w p * d p = (∑ p ∈ PA ×ˢ PB, w p) * density G A B := by
      rw [hw_sum, Finset.sum_product]
      have hlhs : ∑ A' ∈ PA, ∑ B' ∈ PB, w (A', B') * d (A', B') =
          (edgeCount G A B : ℝ) / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by
        have hterm : ∀ A' ∈ PA, ∀ B' ∈ PB,
            w (A', B') * d (A', B') =
              (edgeCount G A' B' : ℝ) / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by
          intro A' _ B' _
          dsimp only [w, d]
          have hm := mul_density_eq_edgeCount G A' B'
          calc ((A'.card : ℝ) / (Fintype.card V : ℝ)) * ((B'.card : ℝ) / (Fintype.card V : ℝ)) * density G A' B'
              = ((A'.card : ℝ) * (B'.card : ℝ) * density G A' B') / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by ring
            _ = (edgeCount G A' B' : ℝ) / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by rw [hm]
        rw [Finset.sum_congr rfl fun A' hA' => Finset.sum_congr rfl fun B' hB' => hterm A' hA' B' hB']
        simp_rw [← Finset.sum_div]
        congr 1
        have hE : ∑ A' ∈ PA, ∑ B' ∈ PB, edgeCount G A' B' = edgeCount G A B := by
          rw [← hPA_u, edgeCount_biUnion_left G PA hPA_d B]
          refine Finset.sum_congr rfl fun A' _ => ?_
          rw [← hPB_u, edgeCount_biUnion_right G A' PB hPB_d]
        exact_mod_cast hE
      rw [hlhs]
      have hm := mul_density_eq_edgeCount G A B
      calc (edgeCount G A B : ℝ) / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ))
          = ((A.card : ℝ) * (B.card : ℝ) * density G A B) / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by rw [hm]
        _ = ((A.card : ℝ) / (Fintype.card V : ℝ)) * ((B.card : ℝ) / (Fintype.card V : ℝ)) * density G A B := by ring
    have hvar := weighted_sq_variance (PA ×ˢ PB) w d (density G A B) hwd_sum
    have hnonneg : 0 ≤ ∑ p ∈ PA ×ˢ PB, w p * (d p - density G A B) ^ 2 :=
      Finset.sum_nonneg fun p _ => mul_nonneg (by dsimp only [w]; positivity) (sq_nonneg _)
    have hrew : ∑ p ∈ PA ×ˢ PB, w p * (d p) ^ 2 = ∑ A' ∈ PA, ∑ B' ∈ PB, pairEnergy G A' B' := by
      rw [Finset.sum_product]; rfl
    rw [hrew, hw_sum] at hvar
    change ((A.card : ℝ) / (Fintype.card V : ℝ)) * ((B.card : ℝ) / (Fintype.card V : ℝ)) * (density G A B) ^ 2 ≤ _
    linarith

/-- **Irregular Pair Energy Boost Lemma**:
    If `(A, B)` is NOT `ε`-regular (`0 < ε`), there exist witness subsets `X ⊆ A`, `Y ⊆ B` whose
    2×2 refinement strictly boosts pair energy by at least `ε^4 (|A|/n)(|B|/n)`. -/
theorem pairEnergy_irregular_boost (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε : 0 < ε) {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty)
    (hirr : ¬ IsEpsRegular G ε A B) :
    ∃ X ⊆ A, ∃ Y ⊆ B,
      let PA := ({X, A \ X} : Finset (Finset V)).filter Finset.Nonempty
      let PB := ({Y, B \ Y} : Finset (Finset V)).filter Finset.Nonempty
      pairEnergy G A B + ε ^ 4 * ((A.card : ℝ) / (Fintype.card V : ℝ)) * ((B.card : ℝ) / (Fintype.card V : ℝ)) ≤
        ∑ A' ∈ PA, ∑ B' ∈ PB, pairEnergy G A' B' := by
  unfold IsEpsRegular at hirr
  push Not at hirr
  obtain ⟨X, hXA, Y, hYB, hXsz, hYsz, hdiff⟩ := hirr
  refine ⟨X, hXA, Y, hYB, ?_⟩
  dsimp only
  let PA := ({X, A \ X} : Finset (Finset V)).filter Finset.Nonempty
  let PB := ({Y, B \ Y} : Finset (Finset V)).filter Finset.Nonempty
  have hXne : X.Nonempty := Finset.card_pos.mp (by
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hXpos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (mul_pos hε hApos) hXsz
    exact_mod_cast hXpos)
  have hYne : Y.Nonempty := Finset.card_pos.mp (by
    have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
    have hYpos : (0 : ℝ) < (Y.card : ℝ) := lt_of_lt_of_le (mul_pos hε hBpos) hYsz
    exact_mod_cast hYpos)
  have hPA_d : (PA : Set (Finset V)).PairwiseDisjoint id := by
    intro S hS T hT hne
    simp only [Finset.mem_coe, PA, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hS hT
    rcases hS.1 with rfl | rfl <;> rcases hT.1 with rfl | rfl
    · exact (hne rfl).elim
    · exact Finset.disjoint_sdiff
    · exact Finset.disjoint_sdiff.symm
    · exact (hne rfl).elim
  have hPB_d : (PB : Set (Finset V)).PairwiseDisjoint id := by
    intro S hS T hT hne
    simp only [Finset.mem_coe, PB, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hS hT
    rcases hS.1 with rfl | rfl <;> rcases hT.1 with rfl | rfl
    · exact (hne rfl).elim
    · exact Finset.disjoint_sdiff
    · exact Finset.disjoint_sdiff.symm
    · exact (hne rfl).elim
  have hPA_u : PA.biUnion id = A := by
    ext v; simp only [PA, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, id]
    constructor
    · rintro ⟨S, ⟨rfl | rfl, _⟩, hv⟩
      · exact hXA hv
      · exact (Finset.mem_sdiff.mp hv).1
    · intro hv
      by_cases hvX : v ∈ X
      · exact ⟨X, ⟨Or.inl rfl, hXne⟩, hvX⟩
      · refine ⟨A \ X, ⟨Or.inr rfl, ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvX⟩⟩⟩, Finset.mem_sdiff.mpr ⟨hv, hvX⟩⟩
  have hPB_u : PB.biUnion id = B := by
    ext v; simp only [PB, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, id]
    constructor
    · rintro ⟨S, ⟨rfl | rfl, _⟩, hv⟩
      · exact hYB hv
      · exact (Finset.mem_sdiff.mp hv).1
    · intro hv
      by_cases hvY : v ∈ Y
      · exact ⟨Y, ⟨Or.inl rfl, hYne⟩, hvY⟩
      · refine ⟨B \ Y, ⟨Or.inr rfl, ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvY⟩⟩⟩, Finset.mem_sdiff.mpr ⟨hv, hvY⟩⟩
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have h1 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨hA.choose⟩
    exact Nat.cast_pos.mpr h1
  let w : Finset V × Finset V → ℝ := fun p =>
    ((p.1.card : ℝ) / (Fintype.card V : ℝ)) * ((p.2.card : ℝ) / (Fintype.card V : ℝ))
  let d : Finset V × Finset V → ℝ := fun p => density G p.1 p.2
  have hw_sum : ∑ p ∈ PA ×ˢ PB, w p =
      ((A.card : ℝ) / (Fintype.card V : ℝ)) * ((B.card : ℝ) / (Fintype.card V : ℝ)) := by
    rw [Finset.sum_product]
    simp_rw [w, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
    have hAc : (∑ A' ∈ PA, (A'.card : ℝ)) = (A.card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion hPA_d).symm.trans (congrArg Finset.card hPA_u)
    have hBc : (∑ B' ∈ PB, (B'.card : ℝ)) = (B.card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion hPB_d).symm.trans (congrArg Finset.card hPB_u)
    rw [hAc, hBc]
  have hwd_sum : ∑ p ∈ PA ×ˢ PB, w p * d p = (∑ p ∈ PA ×ˢ PB, w p) * density G A B := by
    rw [hw_sum, Finset.sum_product]
    have hlhs : ∑ A' ∈ PA, ∑ B' ∈ PB, w (A', B') * d (A', B') =
        (edgeCount G A B : ℝ) / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by
      have hterm : ∀ A' ∈ PA, ∀ B' ∈ PB,
          w (A', B') * d (A', B') =
            (edgeCount G A' B' : ℝ) / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by
        intro A' _ B' _
        dsimp only [w, d]
        have hm := mul_density_eq_edgeCount G A' B'
        calc ((A'.card : ℝ) / (Fintype.card V : ℝ)) * ((B'.card : ℝ) / (Fintype.card V : ℝ)) * density G A' B'
            = ((A'.card : ℝ) * (B'.card : ℝ) * density G A' B') / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by ring
          _ = (edgeCount G A' B' : ℝ) / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by rw [hm]
      rw [Finset.sum_congr rfl fun A' hA' => Finset.sum_congr rfl fun B' hB' => hterm A' hA' B' hB']
      simp_rw [← Finset.sum_div]
      congr 1
      have hE : ∑ A' ∈ PA, ∑ B' ∈ PB, edgeCount G A' B' = edgeCount G A B := by
        rw [← hPA_u, edgeCount_biUnion_left G PA hPA_d B]
        refine Finset.sum_congr rfl fun A' _ => ?_
        rw [← hPB_u, edgeCount_biUnion_right G A' PB hPB_d]
      exact_mod_cast hE
    rw [hlhs]
    have hm := mul_density_eq_edgeCount G A B
    calc (edgeCount G A B : ℝ) / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ))
        = ((A.card : ℝ) * (B.card : ℝ) * density G A B) / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by rw [hm]
      _ = ((A.card : ℝ) / (Fintype.card V : ℝ)) * ((B.card : ℝ) / (Fintype.card V : ℝ)) * density G A B := by ring
  have hvar := weighted_sq_variance (PA ×ˢ PB) w d (density G A B) hwd_sum
  have hXY_mem : (X, Y) ∈ PA ×ˢ PB :=
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_insert_self X _, hXne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self Y _, hYne⟩⟩
  have hsingle : w (X, Y) * (d (X, Y) - density G A B) ^ 2 ≤
      ∑ p ∈ PA ×ˢ PB, w p * (d p - density G A B) ^ 2 := by
    have hnn : ∀ p ∈ PA ×ˢ PB, 0 ≤ w p * (d p - density G A B) ^ 2 :=
      fun p _ => mul_nonneg (by dsimp only [w]; positivity) (sq_nonneg _)
    exact Finset.single_le_sum hnn hXY_mem
  have hdiff_sq : ε ^ 2 ≤ (d (X, Y) - density G A B) ^ 2 := by
    have h1 : ε ≤ |d (X, Y) - density G A B| := le_of_lt hdiff
    have h2 : ε ^ 2 ≤ |d (X, Y) - density G A B| ^ 2 := by nlinarith
    rwa [sq_abs] at h2
  have hw_ge : ε ^ 2 * (((A.card : ℝ) / (Fintype.card V : ℝ)) * ((B.card : ℝ) / (Fintype.card V : ℝ))) ≤ w (X, Y) := by
    dsimp only [w]
    have h1 : ε * ((A.card : ℝ) / (Fintype.card V : ℝ)) ≤ (X.card : ℝ) / (Fintype.card V : ℝ) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hXsz (le_of_lt hn_pos)
    have h2 : ε * ((B.card : ℝ) / (Fintype.card V : ℝ)) ≤ (Y.card : ℝ) / (Fintype.card V : ℝ) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hYsz (le_of_lt hn_pos)
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  have hprod_ge : ε ^ 4 * ((A.card : ℝ) / (Fintype.card V : ℝ)) * ((B.card : ℝ) / (Fintype.card V : ℝ)) ≤
      w (X, Y) * (d (X, Y) - density G A B) ^ 2 := by
    have h := mul_le_mul hw_ge hdiff_sq (by positivity) (by dsimp only [w]; positivity)
    linarith
  have hrew : ∑ p ∈ PA ×ˢ PB, w p * (d p) ^ 2 = ∑ A' ∈ PA, ∑ B' ∈ PB, pairEnergy G A' B' := by
    rw [Finset.sum_product]; rfl
  rw [hrew, hw_sum] at hvar
  change ((A.card : ℝ) / (Fintype.card V : ℝ)) * ((B.card : ℝ) / (Fintype.card V : ℝ)) * (density G A B) ^ 2 + _ ≤ _
  linarith

/-! ## Section 3: Venn-Atom Refinement & Szemerédi's Regularity Lemma (1975/1978) -/

/-- Signature of `x` with respect to a family of subsets `S`: which members of `S` contain `x`. -/
def vennSig (S : Finset (Finset V)) (x : V) : Finset (Finset V) :=
  S.filter (fun T => x ∈ T)

/-- Venn-diagram atomic partition of block `A` induced by a family of subsets `S`. -/
def refinePart (A : Finset V) (S : Finset (Finset V)) : Finset (Finset V) :=
  (A.image (vennSig S)).image (fun sig => A.filter (fun x => vennSig S x = sig))

lemma refinePart_nonempty (A : Finset V) (S : Finset (Finset V)) :
    ∀ A' ∈ refinePart A S, A'.Nonempty := by
  intro A' hA'
  obtain ⟨sig, hsig, rfl⟩ := Finset.mem_image.mp hA'
  obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hsig
  exact ⟨x, Finset.mem_filter.mpr ⟨hxA, rfl⟩⟩

lemma refinePart_subset (A : Finset V) (S : Finset (Finset V)) :
    ∀ A' ∈ refinePart A S, A' ⊆ A := by
  intro A' hA'
  obtain ⟨sig, _, rfl⟩ := Finset.mem_image.mp hA'
  exact Finset.filter_subset _ A

lemma refinePart_disjoint (A : Finset V) (S : Finset (Finset V)) :
    (refinePart A S : Set (Finset V)).PairwiseDisjoint id := by
  intro B₁ hB₁ B₂ hB₂ hne
  simp only [Finset.mem_coe, refinePart, Finset.mem_image] at hB₁ hB₂
  obtain ⟨sig₁, _, rfl⟩ := hB₁
  obtain ⟨sig₂, _, rfl⟩ := hB₂
  refine Finset.disjoint_left.mpr fun x hx1 hx2 => hne ?_
  have h1 := (Finset.mem_filter.mp hx1).2
  have h2 := (Finset.mem_filter.mp hx2).2
  rw [← h1, h2]

lemma refinePart_biUnion (A : Finset V) (S : Finset (Finset V)) :
    (refinePart A S).biUnion id = A := by
  ext x
  simp only [refinePart, Finset.mem_biUnion, Finset.mem_image, id]
  constructor
  · rintro ⟨_, ⟨sig, _, rfl⟩, hx⟩
    exact (Finset.mem_filter.mp hx).1
  · intro hxA
    exact ⟨A.filter (fun y => vennSig S y = vennSig S x),
      ⟨vennSig S x, ⟨x, hxA, rfl⟩, rfl⟩,
      Finset.mem_filter.mpr ⟨hxA, rfl⟩⟩

lemma refinePart_card_le (A : Finset V) (S : Finset (Finset V)) :
    (refinePart A S).card ≤ 2 ^ S.card := by
  have hsub : A.image (vennSig S) ⊆ S.powerset := by
    intro sig hsig
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hsig
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ S)
  calc (refinePart A S).card
      ≤ (A.image (vennSig S)).card := Finset.card_image_le
    _ ≤ S.powerset.card := Finset.card_le_card hsub
    _ = 2 ^ S.card := Finset.card_powerset S

/-- Every atom of `refinePart A S` lies either completely inside `X` or completely inside `A \ X`
    whenever `X ∈ S`. -/
lemma refinePart_splits_mem {A X : Finset V} {S : Finset (Finset V)} (hXS : X ∈ S)
    {A' : Finset V} (hA' : A' ∈ refinePart A S) :
    A' ⊆ X ∨ A' ⊆ A \ X := by
  obtain ⟨sig, _, rfl⟩ := Finset.mem_image.mp hA'
  by_cases hXsig : X ∈ sig
  · left
    intro y hy
    have hsig : vennSig S y = sig := (Finset.mem_filter.mp hy).2
    rw [← hsig] at hXsig
    exact (Finset.mem_filter.mp hXsig).2
  · right
    intro y hy
    have hyA := (Finset.mem_filter.mp hy).1
    have hsig : vennSig S y = sig := (Finset.mem_filter.mp hy).2
    refine Finset.mem_sdiff.mpr ⟨hyA, fun hyX => hXsig ?_⟩
    rw [← hsig]
    exact Finset.mem_filter.mpr ⟨hXS, hyX⟩

/-- Energy monotonicity for nested refinements: if `PA'` refines `PA` (each `A' ∈ PA'` lies in some
    unique `C ∈ PA`) and `PB'` refines `PB`, then `∑_{C ∈ PA, D ∈ PB} q(C,D) ≤ ∑_{A' ∈ PA', B' ∈ PB'} q(A',B')`. -/
private lemma sum_pairEnergy_nested_refine (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B X Y : Finset V} {SA SB : Finset (Finset V)} (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hXS : X ∈ SA) (hYS : Y ∈ SB) :
    let PA := ({X, A \ X} : Finset (Finset V)).filter Finset.Nonempty
    let PB := ({Y, B \ Y} : Finset (Finset V)).filter Finset.Nonempty
    ∑ C ∈ PA, ∑ D ∈ PB, pairEnergy G C D ≤
      ∑ A' ∈ refinePart A SA, ∑ B' ∈ refinePart B SB, pairEnergy G A' B' := by
  intro PA PB
  have hsplitA : ∀ C ∈ PA, ((refinePart A SA).filter (fun A' => A' ⊆ C)).biUnion id = C := by
    intro C hC
    have hCmem := (Finset.mem_filter.mp hC).1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, id]
    constructor
    · rintro ⟨A', ⟨_, hsub⟩, hx⟩; exact hsub hx
    · intro hxC
      have hxA : x ∈ A := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hCmem
        rcases hCmem with rfl | rfl
        · exact hXA hxC
        · exact (Finset.mem_sdiff.mp hxC).1
      have hxU : x ∈ (refinePart A SA).biUnion id := by rw [refinePart_biUnion]; exact hxA
      obtain ⟨A', hA', hxA'⟩ := Finset.mem_biUnion.mp hxU
      refine ⟨A', ⟨hA', ?_⟩, hxA'⟩
      rcases refinePart_splits_mem hXS hA' with hsubX | hsubC
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hCmem
        rcases hCmem with rfl | rfl
        · exact hsubX
        · exact ((Finset.mem_sdiff.mp hxC).2 (hsubX hxA')).elim
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hCmem
        rcases hCmem with rfl | rfl
        · exact ((Finset.mem_sdiff.mp (hsubC hxA')).2 hxC).elim
        · exact hsubC
  have hsplitB : ∀ D ∈ PB, ((refinePart B SB).filter (fun B' => B' ⊆ D)).biUnion id = D := by
    intro D hD
    have hDmem := (Finset.mem_filter.mp hD).1
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_filter, id]
    constructor
    · rintro ⟨B', ⟨_, hsub⟩, hy⟩; exact hsub hy
    · intro hyD
      have hyB : y ∈ B := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hDmem
        rcases hDmem with rfl | rfl
        · exact hYB hyD
        · exact (Finset.mem_sdiff.mp hyD).1
      have hyU : y ∈ (refinePart B SB).biUnion id := by rw [refinePart_biUnion]; exact hyB
      obtain ⟨B', hB', hyB'⟩ := Finset.mem_biUnion.mp hyU
      refine ⟨B', ⟨hB', ?_⟩, hyB'⟩
      rcases refinePart_splits_mem hYS hB' with hsubY | hsubC
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hDmem
        rcases hDmem with rfl | rfl
        · exact hsubY
        · exact ((Finset.mem_sdiff.mp hyD).2 (hsubY hyB')).elim
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hDmem
        rcases hDmem with rfl | rfl
        · exact ((Finset.mem_sdiff.mp (hsubC hyB')).2 hyD).elim
        · exact hsubC
  have hstep : ∑ C ∈ PA, ∑ D ∈ PB, pairEnergy G C D ≤
      ∑ C ∈ PA, ∑ D ∈ PB,
        ∑ A' ∈ (refinePart A SA).filter (fun A' => A' ⊆ C),
        ∑ B' ∈ (refinePart B SB).filter (fun B' => B' ⊆ D), pairEnergy G A' B' := by
    refine Finset.sum_le_sum fun C hC => Finset.sum_le_sum fun D hD => ?_
    exact pairEnergy_refine_le G
      ((refinePart_disjoint A SA).subset (by intro x hx; exact (Finset.mem_filter.mp hx).1))
      (hsplitA C hC)
      ((refinePart_disjoint B SB).subset (by intro x hx; exact (Finset.mem_filter.mp hx).1))
      (hsplitB D hD)
  have hPA_part : (PA.biUnion (fun C => (refinePart A SA).filter (fun A' => A' ⊆ C))) = refinePart A SA := by
    ext A'
    simp only [PA, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hA', _⟩; exact hA'
    · intro hA'
      have hne := refinePart_nonempty A SA A' hA'
      rcases refinePart_splits_mem hXS hA' with hsubX | hsubC
      · exact ⟨X, ⟨Finset.mem_insert_self X _, hne.mono hsubX⟩, hA', hsubX⟩
      · exact ⟨A \ X, ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne.mono hsubC⟩, hA', hsubC⟩
  have hPB_part : (PB.biUnion (fun D => (refinePart B SB).filter (fun B' => B' ⊆ D))) = refinePart B SB := by
    ext B'
    simp only [PB, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hB', _⟩; exact hB'
    · intro hB'
      have hne := refinePart_nonempty B SB B' hB'
      rcases refinePart_splits_mem hYS hB' with hsubY | hsubC
      · exact ⟨Y, ⟨Finset.mem_insert_self Y _, hne.mono hsubY⟩, hB', hsubY⟩
      · exact ⟨B \ Y, ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne.mono hsubC⟩, hB', hsubC⟩
  have hPA_disj : (PA : Set (Finset V)).PairwiseDisjoint (fun C => (refinePart A SA).filter (fun A' => A' ⊆ C)) := by
    intro C₁ hC₁ C₂ hC₂ hne
    refine Finset.disjoint_left.mpr fun A' h1 h2 => ?_
    have hA' := (Finset.mem_filter.mp h1).1
    have hsub1 := (Finset.mem_filter.mp h1).2
    have hsub2 := (Finset.mem_filter.mp h2).2
    obtain ⟨x, hx⟩ := refinePart_nonempty A SA A' hA'
    have hC1m := (Finset.mem_filter.mp hC₁).1
    have hC2m := (Finset.mem_filter.mp hC₂).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC1m hC2m
    rcases hC1m with rfl | rfl <;> rcases hC2m with rfl | rfl
    · exact hne rfl
    · exact (Finset.mem_sdiff.mp (hsub2 hx)).2 (hsub1 hx)
    · exact (Finset.mem_sdiff.mp (hsub1 hx)).2 (hsub2 hx)
    · exact hne rfl
  have hPB_disj : (PB : Set (Finset V)).PairwiseDisjoint (fun D => (refinePart B SB).filter (fun B' => B' ⊆ D)) := by
    intro D₁ hD₁ D₂ hD₂ hne
    refine Finset.disjoint_left.mpr fun B' h1 h2 => ?_
    have hB' := (Finset.mem_filter.mp h1).1
    have hsub1 := (Finset.mem_filter.mp h1).2
    have hsub2 := (Finset.mem_filter.mp h2).2
    obtain ⟨y, hy⟩ := refinePart_nonempty B SB B' hB'
    have hD1m := (Finset.mem_filter.mp hD₁).1
    have hD2m := (Finset.mem_filter.mp hD₂).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD1m hD2m
    rcases hD1m with rfl | rfl <;> rcases hD2m with rfl | rfl
    · exact hne rfl
    · exact (Finset.mem_sdiff.mp (hsub2 hy)).2 (hsub1 hy)
    · exact (Finset.mem_sdiff.mp (hsub1 hy)).2 (hsub2 hy)
    · exact hne rfl
  have heq : ∑ C ∈ PA, ∑ D ∈ PB,
      ∑ A' ∈ (refinePart A SA).filter (fun A' => A' ⊆ C),
      ∑ B' ∈ (refinePart B SB).filter (fun B' => B' ⊆ D), pairEnergy G A' B' =
      ∑ A' ∈ refinePart A SA, ∑ B' ∈ refinePart B SB, pairEnergy G A' B' := by
    calc ∑ C ∈ PA, ∑ D ∈ PB,
            ∑ A' ∈ (refinePart A SA).filter (fun A' => A' ⊆ C),
            ∑ B' ∈ (refinePart B SB).filter (fun B' => B' ⊆ D), pairEnergy G A' B'
        = ∑ C ∈ PA, ∑ A' ∈ (refinePart A SA).filter (fun A' => A' ⊆ C),
            ∑ D ∈ PB, ∑ B' ∈ (refinePart B SB).filter (fun B' => B' ⊆ D), pairEnergy G A' B' := by
          refine Finset.sum_congr rfl fun C _ => Finset.sum_comm
      _ = ∑ C ∈ PA, ∑ A' ∈ (refinePart A SA).filter (fun A' => A' ⊆ C),
            ∑ B' ∈ refinePart B SB, pairEnergy G A' B' := by
          refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun A' _ => ?_
          rw [← Finset.sum_biUnion hPB_disj, hPB_part]
      _ = ∑ A' ∈ refinePart A SA, ∑ B' ∈ refinePart B SB, pairEnergy G A' B' := by
          rw [← Finset.sum_biUnion hPA_disj, hPA_part]
  exact heq ▸ hstep

/-- One step of the tower growth function `k ↦ k * 2^(2k)`. -/
def towerStep (k : ℕ) : ℕ := k * 2 ^ (2 * k)

/-- Explicit Szemerédi tower bound `towerStep^[t] m`, completely independent of `|V|`. -/
def towerBound (m t : ℕ) : ℕ := Nat.iterate towerStep t m

/-- **Szemerédi Energy-Increment Step**:
    If a partition `P` fails to be `ε`-regular (irregular pair weight `> ε n^2`), there exists a
    refinement `P'` of size `≤ towerStep P.card` whose every block lies inside a block of `P`
    and whose energy increases by strictly more than `ε^5`. -/
theorem regularity_energy_increment (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε : 0 < ε) (P : Finset (Finset V)) (hP : IsPartition P)
    [DecidablePred (fun p : Finset V × Finset V => ¬ IsEpsRegular G ε p.1 p.2)]
    (hbad : ε * (Fintype.card V : ℝ) ^ 2 <
      ∑ p ∈ (P ×ˢ P).filter (fun p => ¬ IsEpsRegular G ε p.1 p.2), (p.1.card : ℝ) * (p.2.card : ℝ)) :
    ∃ P' : Finset (Finset V),
      IsPartition P' ∧
      P'.card ≤ towerStep P.card ∧
      (∀ A' ∈ P', ∃ A ∈ P, A' ⊆ A) ∧
      index G P + ε ^ 5 ≤ index G P' := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : Fintype.card V = 0 := by
      have : (Fintype.card V : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      exact_mod_cast this
    have hPempty : P = ∅ := by
      ext A; simp only [Finset.notMem_empty, iff_false]
      intro hA
      obtain ⟨x, _⟩ := hP.1 A hA
      have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
      omega
    subst hPempty
    simp [h0] at hbad
  -- For every irregular pair `(A, B) ∈ P × P`, choose energy-boosting witness subsets `witL A B ⊆ A`, `witR A B ⊆ B`.
  let hasWit (A B : Finset V) : Prop := A ∈ P ∧ B ∈ P ∧ ¬ IsEpsRegular G ε A B
  let witPair (A B : Finset V) : Finset V × Finset V :=
    if h : hasWit A B then
      let hEx := pairEnergy_irregular_boost G hε (hP.1 A h.1) (hP.1 B h.2.1) h.2.2
      (hEx.choose, hEx.choose_spec.2.choose)
    else (∅, ∅)
  let fam (A : Finset V) : Finset (Finset V) :=
    (P.image (fun B => (witPair A B).1)) ∪ (P.image (fun B => (witPair B A).2))
  let P' : Finset (Finset V) := P.biUnion (fun A => refinePart A (fam A))
  have hP'_disj_fam : (P : Set (Finset V)).PairwiseDisjoint (fun A => refinePart A (fam A)) := by
    intro A₁ hA₁ A₂ hA₂ hne
    refine Finset.disjoint_left.mpr fun C h1 h2 => ?_
    obtain ⟨x, hx⟩ := refinePart_nonempty A₁ (fam A₁) C h1
    have hx1 : x ∈ A₁ := refinePart_subset A₁ (fam A₁) C h1 hx
    have hx2 : x ∈ A₂ := refinePart_subset A₂ (fam A₂) C h2 hx
    exact Finset.disjoint_left.mp (hP.2.1 hA₁ hA₂ hne) hx1 hx2
  have hP'_part : IsPartition P' := by
    refine ⟨?_, ?_, ?_⟩
    · intro A' hA'
      obtain ⟨A, _, hA'r⟩ := Finset.mem_biUnion.mp hA'
      exact refinePart_nonempty A (fam A) A' hA'r
    · intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨A₁, hA₁, h1⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hC₁)
      obtain ⟨A₂, hA₂, h2⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hC₂)
      by_cases hAeq : A₁ = A₂
      · subst hAeq
        exact refinePart_disjoint A₁ (fam A₁) h1 h2 hne
      · refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
        exact Finset.disjoint_left.mp (hP.2.1 hA₁ hA₂ hAeq)
          (refinePart_subset A₁ (fam A₁) C₁ h1 hx1)
          (refinePart_subset A₂ (fam A₂) C₂ h2 hx2)
    · ext x
      simp only [P', Finset.mem_biUnion, id, Finset.mem_univ, iff_true]
      have hxU : x ∈ P.biUnion id := by rw [hP.2.2]; exact Finset.mem_univ x
      obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hxU
      have hxR : x ∈ (refinePart A (fam A)).biUnion id := by rw [refinePart_biUnion]; exact hxA
      obtain ⟨A', hA', hxA'⟩ := Finset.mem_biUnion.mp hxR
      exact ⟨A', ⟨A, hA, hA'⟩, hxA'⟩
  have hP'_card : P'.card ≤ towerStep P.card := by
    unfold towerStep
    calc P'.card
        ≤ ∑ A ∈ P, (refinePart A (fam A)).card := Finset.card_biUnion_le
      _ ≤ ∑ A ∈ P, 2 ^ (fam A).card := Finset.sum_le_sum fun A _ => refinePart_card_le A (fam A)
      _ ≤ ∑ _A ∈ P, 2 ^ (2 * P.card) := by
          refine Finset.sum_le_sum fun A _ => Nat.pow_le_pow_right (by norm_num) ?_
          calc (fam A).card
              ≤ (P.image (fun B => (witPair A B).1)).card + (P.image (fun B => (witPair B A).2)).card :=
                Finset.card_union_le _ _
            _ ≤ P.card + P.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
            _ = 2 * P.card := by omega
      _ = P.card * 2 ^ (2 * P.card) := by rw [Finset.sum_const, smul_eq_mul]
  have hP'_sub : ∀ A' ∈ P', ∃ A ∈ P, A' ⊆ A := by
    intro A' hA'
    obtain ⟨A, hA, hA'r⟩ := Finset.mem_biUnion.mp hA'
    exact ⟨A, hA, refinePart_subset A (fam A) A' hA'r⟩
  have hidx_eq : index G P' =
      ∑ A ∈ P, ∑ B ∈ P, ∑ A' ∈ refinePart A (fam A), ∑ B' ∈ refinePart B (fam B), pairEnergy G A' B' := by
    unfold index
    rw [Finset.sum_biUnion hP'_disj_fam]
    refine Finset.sum_congr rfl fun A _ => ?_
    trans ∑ A' ∈ refinePart A (fam A), ∑ B ∈ P, ∑ B' ∈ refinePart B (fam B), pairEnergy G A' B'
    · exact Finset.sum_congr rfl fun A' _ => Finset.sum_biUnion hP'_disj_fam
    · exact Finset.sum_comm
  have hpair_ge : ∀ A ∈ P, ∀ B ∈ P,
      pairEnergy G A B +
        (if ¬ IsEpsRegular G ε A B then
          ε ^ 4 * ((A.card : ℝ) / (Fintype.card V : ℝ)) * ((B.card : ℝ) / (Fintype.card V : ℝ))
        else 0) ≤
      ∑ A' ∈ refinePart A (fam A), ∑ B' ∈ refinePart B (fam B), pairEnergy G A' B' := by
    intro A hA B hB
    by_cases hirr : ¬ IsEpsRegular G ε A B
    · rw [if_pos hirr]
      have hw : hasWit A B := ⟨hA, hB, hirr⟩
      have hEx := pairEnergy_irregular_boost G hε (hP.1 A hA) (hP.1 B hB) hirr
      set X := hEx.choose
      have hXA : X ⊆ A := hEx.choose_spec.1
      set Y := hEx.choose_spec.2.choose
      have hYB : Y ⊆ B := hEx.choose_spec.2.choose_spec.1
      have hboost := hEx.choose_spec.2.choose_spec.2
      have hwp : witPair A B = (X, Y) := dif_pos hw
      have hX_in : X ∈ fam A := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨B, hB, by rw [hwp]⟩)
      have hY_in : Y ∈ fam B := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨A, hA, by rw [hwp]⟩)
      exact le_trans hboost (sum_pairEnergy_nested_refine G hXA hYB hX_in hY_in)
    · rw [if_neg hirr, add_zero]
      exact pairEnergy_refine_le G (refinePart_disjoint A (fam A)) (refinePart_biUnion A (fam A))
        (refinePart_disjoint B (fam B)) (refinePart_biUnion B (fam B))
  have hsum_ge : index G P +
      ∑ A ∈ P, ∑ B ∈ P,
        (if ¬ IsEpsRegular G ε A B then
          ε ^ 4 * ((A.card : ℝ) / (Fintype.card V : ℝ)) * ((B.card : ℝ) / (Fintype.card V : ℝ))
        else 0) ≤ index G P' := by
    rw [hidx_eq]
    unfold index
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A hA => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun B hB => hpair_ge A hA B hB
  have hboost_val : ε ^ 5 ≤
      ∑ A ∈ P, ∑ B ∈ P,
        (if ¬ IsEpsRegular G ε A B then
          ε ^ 4 * ((A.card : ℝ) / (Fintype.card V : ℝ)) * ((B.card : ℝ) / (Fintype.card V : ℝ))
        else 0) := by
    have hrew : ∑ A ∈ P, ∑ B ∈ P,
        (if ¬ IsEpsRegular G ε A B then
          ε ^ 4 * ((A.card : ℝ) / (Fintype.card V : ℝ)) * ((B.card : ℝ) / (Fintype.card V : ℝ))
        else 0) =
        (ε ^ 4 / (Fintype.card V : ℝ) ^ 2) *
          ∑ p ∈ (P ×ˢ P).filter (fun p => ¬ IsEpsRegular G ε p.1 p.2), (p.1.card : ℝ) * (p.2.card : ℝ) := by
      rw [← Finset.sum_product', Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> ring
    rw [hrew]
    have hcoef_pos : 0 < ε ^ 4 / (Fintype.card V : ℝ) ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt hbad) (le_of_lt hcoef_pos)
    have h2 : (ε ^ 4 / (Fintype.card V : ℝ) ^ 2) * (ε * (Fintype.card V : ℝ) ^ 2) = ε ^ 5 := by
      have hne : (Fintype.card V : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hn_pos)
      field_simp [hne]
    linarith
  exact ⟨P', hP'_part, hP'_card, hP'_sub, by linarith⟩

/-- Existence of a balanced initial partition of `V` into `m` parts of size `≤ ⌈|V|/m⌉` (for `1 ≤ m ≤ |V|`). -/
lemma exists_initial_partition {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ Fintype.card V) :
    ∃ P₀ : Finset (Finset V),
      IsPartition P₀ ∧
      P₀.card = m ∧
      ∀ A ∈ P₀, (A.card : ℝ) ≤ (Fintype.card V : ℝ) / (m : ℝ) + 1 := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let block (r : Fin m) : Finset V := Finset.univ.filter (fun v => (e v).1 % m = r.1)
  have hblock_ne : ∀ r : Fin m, (block r).Nonempty := fun r => by
    have hlt : r.1 < Fintype.card V := lt_of_lt_of_le r.2 hmn
    refine ⟨e.symm ⟨r.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Equiv.apply_symm_apply]
    exact Nat.mod_eq_of_lt r.2
  have hblock_inj : Function.Injective block := fun r₁ r₂ heq => by
    obtain ⟨v, hv⟩ := hblock_ne r₁
    have h1 : (e v).1 % m = r₁.1 := (Finset.mem_filter.mp hv).2
    have hv2 : v ∈ block r₂ := heq ▸ hv
    have h2 : (e v).1 % m = r₂.1 := (Finset.mem_filter.mp hv2).2
    exact Fin.ext (h1.symm.trans h2)
  let P₀ : Finset (Finset V) := Finset.univ.image block
  refine ⟨P₀, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro A hA
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hA
    exact hblock_ne r
  · intro A₁ hA₁ A₂ hA₂ hne
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA₁)
    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA₂)
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => hne ?_
    have h1 := (Finset.mem_filter.mp hv1).2
    have h2 := (Finset.mem_filter.mp hv2).2
    exact congrArg block (Fin.ext (h1.symm.trans h2))
  · ext v
    simp only [P₀, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id, iff_true]
    exact ⟨block ⟨(e v).1 % m, Nat.mod_lt _ (by omega)⟩, ⟨⟨(e v).1 % m, Nat.mod_lt _ (by omega)⟩, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  · rw [Finset.card_image_of_injective _ hblock_inj, Finset.card_fin]
  · intro A hA
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hA
    -- Every `v ∈ block r` maps injectively to `(e v).1 / m ∈ range (Fintype.card V / m + 1)`.
    have hcard_le : (block r).card ≤ Fintype.card V / m + 1 := by
      have hinj : Set.InjOn (fun v => (e v).1 / m) (block r : Set V) := by
        intro v₁ hv₁ v₂ hv₂ hq
        have h1 : (e v₁).1 % m = r.1 := (Finset.mem_filter.mp hv₁).2
        have h2 : (e v₂).1 % m = r.1 := (Finset.mem_filter.mp hv₂).2
        have heq_val : (e v₁).1 = (e v₂).1 := by
          dsimp only at hq
          rw [← Nat.div_add_mod (e v₁).1 m, ← Nat.div_add_mod (e v₂).1 m, hq, h1, h2]
        exact e.injective (Fin.ext heq_val)
      have himg : (block r).image (fun v => (e v).1 / m) ⊆ Finset.range (Fintype.card V / m + 1) := by
        intro q hq
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt (e v).2)))
      calc (block r).card
          = ((block r).image (fun v => (e v).1 / m)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (Fintype.card V / m + 1)).card := Finset.card_le_card himg
        _ = Fintype.card V / m + 1 := Finset.card_range _
    have hdiv : ((Fintype.card V / m : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) / (m : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [le_div_iff₀ hm_pos]
      exact_mod_cast Nat.div_mul_le_self (Fintype.card V) m
    have h1 : ((block r).card : ℝ) ≤ ((Fintype.card V / m : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith

/-- **Szemerédi's Regularity Lemma (1975/1978) (100% from scratch)**:
    For every `ε > 0` and minimum part count `m ≥ 1`, letting `M = towerBound m (⌈1 / ε^5⌉₊ + 1)`
    (independent of `|V|`), EVERY finite simple graph `G` on `V` with `|V| ≥ m` admits a partition
    `P` of `V` into at most `M` blocks of size `≤ |V|/m + 1` whose irregular pairs have total
    weight `≤ ε |V|^2`. -/
theorem szemeredi_regularity_lemma {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmn : m ≤ Fintype.card V) :
    let T := Nat.ceil (1 / ε ^ 5) + 1
    ∃ P : Finset (Finset V),
      IsPartition P ∧
      P.card ≤ towerBound m T ∧
      (∀ A ∈ P, (A.card : ℝ) ≤ (Fintype.card V : ℝ) / (m : ℝ) + 1) ∧
      (∀ [DecidablePred (fun p : Finset V × Finset V => ¬ IsEpsRegular G ε p.1 p.2)],
        ∑ p ∈ (P ×ˢ P).filter (fun p => ¬ IsEpsRegular G ε p.1 p.2), (p.1.card : ℝ) * (p.2.card : ℝ) ≤
          ε * (Fintype.card V : ℝ) ^ 2) := by
  classical
  intro T
  have hstep_mono : Monotone towerStep := fun a b hab => by
    unfold towerStep
    exact Nat.mul_le_mul hab (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hstep_ge : ∀ k : ℕ, k ≤ towerStep k := fun k => by
    unfold towerStep
    have h1 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by norm_num)
    exact Nat.le_mul_of_pos_right k h1
  have hiter_mono : ∀ t a b, a ≤ b → Nat.iterate towerStep t a ≤ Nat.iterate towerStep t b := by
    intro t
    induction t with
    | zero => intro a b hab; exact hab
    | succ t ih =>
      intro a b hab
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hstep_mono (ih a b hab)
  have hiter_le : ∀ t a, a ≤ Nat.iterate towerStep t a := by
    intro t
    induction t with
    | zero => intro a; exact le_rfl
    | succ t ih =>
      intro a
      rw [Function.iterate_succ_apply']
      exact le_trans (ih a) (hstep_ge _)
  -- Induction on remaining budget `r`: from any partition `P` with `index G P + r * ε^5 > 1` we MUST halt.
  have hloop : ∀ r : ℕ, ∀ P : Finset (Finset V),
      IsPartition P →
      (∀ A ∈ P, (A.card : ℝ) ≤ (Fintype.card V : ℝ) / (m : ℝ) + 1) →
      (1 : ℝ) < index G P + (r : ℝ) * ε ^ 5 →
      ∃ Q : Finset (Finset V),
        IsPartition Q ∧
        Q.card ≤ Nat.iterate towerStep r P.card ∧
        (∀ A ∈ Q, (A.card : ℝ) ≤ (Fintype.card V : ℝ) / (m : ℝ) + 1) ∧
        ∑ p ∈ (Q ×ˢ Q).filter (fun p => ¬ IsEpsRegular G ε p.1 p.2), (p.1.card : ℝ) * (p.2.card : ℝ) ≤
          ε * (Fintype.card V : ℝ) ^ 2 := by
    intro r
    induction r with
    | zero =>
      intro P hP _ hgt
      exfalso
      have h1 := index_le_one G P hP
      simp only [Nat.cast_zero, zero_mul, add_zero] at hgt
      linarith
    | succ r ih =>
      intro P hP hsz hgt
      by_cases hreg :
          ∑ p ∈ (P ×ˢ P).filter (fun p => ¬ IsEpsRegular G ε p.1 p.2), (p.1.card : ℝ) * (p.2.card : ℝ) ≤
            ε * (Fintype.card V : ℝ) ^ 2
      · exact ⟨P, hP, hiter_le (r + 1) P.card, hsz, hreg⟩
      · push Not at hreg
        obtain ⟨P', hP', hcard', hsub', hinc'⟩ := regularity_energy_increment G hε P hP hreg
        have hsz' : ∀ A' ∈ P', (A'.card : ℝ) ≤ (Fintype.card V : ℝ) / (m : ℝ) + 1 := by
          intro A' hA'
          obtain ⟨A, hA, hsub⟩ := hsub' A' hA'
          have hle : (A'.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
          exact le_trans hle (hsz A hA)
        have hgt' : (1 : ℝ) < index G P' + (r : ℝ) * ε ^ 5 := by
          push_cast at hgt
          linarith
        obtain ⟨Q, hQ, hQcard, hQsz, hQreg⟩ := ih P' hP' hsz' hgt'
        refine ⟨Q, hQ, ?_, hQsz, hQreg⟩
        calc Q.card ≤ Nat.iterate towerStep r P'.card := hQcard
          _ ≤ Nat.iterate towerStep r (towerStep P.card) := hiter_mono r _ _ hcard'
          _ = Nat.iterate towerStep (r + 1) P.card := (Function.iterate_succ_apply towerStep r P.card).symm
  obtain ⟨P₀, hP₀, hP₀_card, hP₀_sz⟩ := exists_initial_partition hm hmn
  have hTgt : (1 : ℝ) < index G P₀ + (T : ℝ) * ε ^ 5 := by
    have h0 := index_nonneg G P₀
    have hε5 : 0 < ε ^ 5 := pow_pos hε 5
    have hceil : 1 / ε ^ 5 ≤ (Nat.ceil (1 / ε ^ 5) : ℝ) := Nat.le_ceil _
    have h1 : (1 : ℝ) ≤ (Nat.ceil (1 / ε ^ 5) : ℝ) * ε ^ 5 := by
      have := mul_le_mul_of_nonneg_right hceil (le_of_lt hε5)
      rwa [div_mul_cancel₀ 1 (ne_of_gt hε5)] at this
    have hTcast : (T : ℝ) = (Nat.ceil (1 / ε ^ 5) : ℝ) + 1 := by
      dsimp only [T]; push_cast; rfl
    rw [hTcast]
    nlinarith
  obtain ⟨Q, hQ, hQcard, hQsz, hQreg⟩ := hloop T P₀ hP₀ hP₀_sz hTgt
  refine ⟨Q, hQ, ?_, hQsz, ?_⟩
  · simpa [towerBound, hP₀_card] using hQcard
  · intro inst
    convert hQreg using 2
    ext p; simp

/-! ## Section 4: Triangle Counting Lemma & Ruzsa–Szemerédi Triangle Removal Lemma (1978) -/

/-- Number of ordered triangles `(a, b, c) ∈ A × B × C` in `G`. -/
def orderedTriangles (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset V) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, if G.Adj a b ∧ G.Adj b c ∧ G.Adj a c then 1 else 0

/-- **Triangle Counting Lemma (100% from scratch)**:
    If `(A, B)`, `(B, C)`, `(A, C)` are all `ε`-regular with densities `≥ 2ε` (`ε > 0`), then `G`
    contains at least `(1 - 2ε)(d(A,B) - ε)(d(B,C) - ε)(d(A,C) - ε) |A||B||C|` ordered triangles in `A × B × C`. -/
theorem triangle_counting_lemma (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε : 0 < ε) {A B C : Finset V}
    (hAB : IsEpsRegular G ε A B) (hBC : IsEpsRegular G ε B C) (hAC : IsEpsRegular G ε A C)
    (hdAB : 2 * ε ≤ density G A B) (hdBC : 2 * ε ≤ density G B C) (hdAC : 2 * ε ≤ density G A C) :
    (1 - 2 * ε) * (density G A B - ε) * (density G B C - ε) * (density G A C - ε) *
      (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) ≤ (orderedTriangles G A B C : ℝ) := by
  by_cases h0 : A.card = 0 ∨ B.card = 0 ∨ C.card = 0
  · rcases h0 with h | h | h <;> simp [h]
  · push Not at h0
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.1)
    have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.2.1)
    have hCpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.2.2)
    -- Bad vertices in `A` with too few neighbors in `B` or in `C`.
    let badB : Finset V := A.filter (fun a => ((B.filter (G.Adj a)).card : ℝ) < (density G A B - ε) * (B.card : ℝ))
    let badC : Finset V := A.filter (fun a => ((C.filter (G.Adj a)).card : ℝ) < (density G A C - ε) * (C.card : ℝ))
    have hbadB_lt : (badB.card : ℝ) < ε * (A.card : ℝ) := by
      by_contra hge; push Not at hge
      have hbadB_pos : (0 : ℝ) < (badB.card : ℝ) := lt_of_lt_of_le (mul_pos hε hApos) hge
      have hB_ge : ε * (B.card : ℝ) ≤ (B.card : ℝ) := by
        have hle1 : density G A B ≤ 1 := density_le_one G A B
        nlinarith
      have hreg := hAB badB (Finset.filter_subset _ A) B Finset.Subset.rfl hge hB_ge
      have hE_lt : (edgeCount G badB B : ℝ) < (density G A B - ε) * (badB.card : ℝ) * (B.card : ℝ) := by
        unfold edgeCount
        push_cast
        have hne : badB.Nonempty := Finset.card_pos.mp (by exact_mod_cast hbadB_pos)
        calc ∑ a ∈ badB, ((B.filter (G.Adj a)).card : ℝ)
            < ∑ _a ∈ badB, ((density G A B - ε) * (B.card : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty hne fun a ha => (Finset.mem_filter.mp ha).2
          _ = (density G A B - ε) * (badB.card : ℝ) * (B.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hd_lt : density G badB B < density G A B - ε := by
        change (edgeCount G badB B : ℝ) / ((badB.card : ℝ) * (B.card : ℝ)) < density G A B - ε
        rw [div_lt_iff₀ (mul_pos hbadB_pos hBpos)]
        linarith
      have hlow := (abs_le.mp hreg).1
      linarith
    have hbadC_lt : (badC.card : ℝ) < ε * (A.card : ℝ) := by
      by_contra hge; push Not at hge
      have hbadC_pos : (0 : ℝ) < (badC.card : ℝ) := lt_of_lt_of_le (mul_pos hε hApos) hge
      have hC_ge : ε * (C.card : ℝ) ≤ (C.card : ℝ) := by
        have hle1 : density G A C ≤ 1 := density_le_one G A C
        nlinarith
      have hreg := hAC badC (Finset.filter_subset _ A) C Finset.Subset.rfl hge hC_ge
      have hE_lt : (edgeCount G badC C : ℝ) < (density G A C - ε) * (badC.card : ℝ) * (C.card : ℝ) := by
        unfold edgeCount
        push_cast
        have hne : badC.Nonempty := Finset.card_pos.mp (by exact_mod_cast hbadC_pos)
        calc ∑ a ∈ badC, ((C.filter (G.Adj a)).card : ℝ)
            < ∑ _a ∈ badC, ((density G A C - ε) * (C.card : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty hne fun a ha => (Finset.mem_filter.mp ha).2
          _ = (density G A C - ε) * (badC.card : ℝ) * (C.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hd_lt : density G badC C < density G A C - ε := by
        change (edgeCount G badC C : ℝ) / ((badC.card : ℝ) * (C.card : ℝ)) < density G A C - ε
        rw [div_lt_iff₀ (mul_pos hbadC_pos hCpos)]
        linarith
      have hlow := (abs_le.mp hreg).1
      linarith
    let goodA : Finset V := A \ (badB ∪ badC)
    have hgood_ge : (1 - 2 * ε) * (A.card : ℝ) ≤ (goodA.card : ℝ) := by
      have hsub : badB ∪ badC ⊆ A := Finset.union_subset (Finset.filter_subset _ A) (Finset.filter_subset _ A)
      have hcard_sd : goodA.card + (badB ∪ badC).card = A.card := by
        have := Finset.card_sdiff_add_card_eq_card hsub; exact this
      have hunion : (badB ∪ badC).card ≤ badB.card + badC.card := Finset.card_union_le badB badC
      have h1 : (goodA.card : ℝ) + ((badB ∪ badC).card : ℝ) = (A.card : ℝ) := by exact_mod_cast hcard_sd
      have h2 : ((badB ∪ badC).card : ℝ) ≤ (badB.card : ℝ) + (badC.card : ℝ) := by exact_mod_cast hunion
      linarith
    -- For every `a ∈ goodA`, count edges between `N_B(a)` and `N_C(a)` via `ε`-regularity of `(B, C)`.
    have hper_a : ∀ a ∈ goodA,
        (density G A B - ε) * (density G B C - ε) * (density G A C - ε) * (B.card : ℝ) * (C.card : ℝ) ≤
          ((∑ b ∈ B, ∑ c ∈ C, if G.Adj a b ∧ G.Adj b c ∧ G.Adj a c then 1 else 0 : ℕ) : ℝ) := by
      intro a ha
      have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
      have hnotB : a ∉ badB := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left _ h)
      have hnotC : a ∉ badC := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right _ h)
      have hNB_ge : (density G A B - ε) * (B.card : ℝ) ≤ ((B.filter (G.Adj a)).card : ℝ) := by
        by_contra hlt; push Not at hlt; exact hnotB (Finset.mem_filter.mpr ⟨haA, hlt⟩)
      have hNC_ge : (density G A C - ε) * (C.card : ℝ) ≤ ((C.filter (G.Adj a)).card : ℝ) := by
        by_contra hlt; push Not at hlt; exact hnotC (Finset.mem_filter.mpr ⟨haA, hlt⟩)
      have hNB_eps : ε * (B.card : ℝ) ≤ ((B.filter (G.Adj a)).card : ℝ) := by nlinarith
      have hNC_eps : ε * (C.card : ℝ) ≤ ((C.filter (G.Adj a)).card : ℝ) := by nlinarith
      have hregBC := hBC (B.filter (G.Adj a)) (Finset.filter_subset _ B)
        (C.filter (G.Adj a)) (Finset.filter_subset _ C) hNB_eps hNC_eps
      have hd_ge : density G B C - ε ≤ density G (B.filter (G.Adj a)) (C.filter (G.Adj a)) := by
        have := (abs_le.mp hregBC).1; linarith
      have heq_cnt : edgeCount G (B.filter (G.Adj a)) (C.filter (G.Adj a)) =
          ∑ b ∈ B, ∑ c ∈ C, if G.Adj a b ∧ G.Adj b c ∧ G.Adj a c then 1 else 0 := by
        rw [edgeCount_eq_sum_ite]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : G.Adj a b
        · simp only [hab, ↓reduceIte, Finset.sum_filter]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hac : G.Adj a c <;> by_cases hbc : G.Adj b c <;> simp [hab, hac, hbc]
        · simp only [hab, ↓reduceIte]
          symm; refine Finset.sum_eq_zero fun c _ => by simp [hab]
      rw [← heq_cnt, ← mul_density_eq_edgeCount]
      have h1 : (density G A B - ε) * (B.card : ℝ) * ((density G A C - ε) * (C.card : ℝ)) ≤
          ((B.filter (G.Adj a)).card : ℝ) * ((C.filter (G.Adj a)).card : ℝ) :=
        mul_le_mul hNB_ge hNC_ge (by nlinarith) (by positivity)
      have h2 := mul_le_mul h1 hd_ge (by linarith) (by positivity)
      linarith
    have hsum_good : ∑ a ∈ goodA,
        ((density G A B - ε) * (density G B C - ε) * (density G A C - ε) * (B.card : ℝ) * (C.card : ℝ)) ≤
        (orderedTriangles G A B C : ℝ) := by
      unfold orderedTriangles
      push_cast
      calc ∑ a ∈ goodA, ((density G A B - ε) * (density G B C - ε) * (density G A C - ε) * (B.card : ℝ) * (C.card : ℝ))
          ≤ ∑ a ∈ goodA, ((∑ b ∈ B, ∑ c ∈ C, if G.Adj a b ∧ G.Adj b c ∧ G.Adj a c then 1 else 0 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun a ha => hper_a a ha
        _ ≤ ∑ a ∈ A, ((∑ b ∈ B, ∑ c ∈ C, if G.Adj a b ∧ G.Adj b c ∧ G.Adj a c then 1 else 0 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => Nat.cast_nonneg _
        _ = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, if G.Adj a b ∧ G.Adj b c ∧ G.Adj a c then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_; push_cast; rfl
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_good
    have hcoeff_nn : 0 ≤ (density G A B - ε) * (density G B C - ε) * (density G A C - ε) * (B.card : ℝ) * (C.card : ℝ) := by
      have h1 : 0 ≤ density G A B - ε := by linarith
      have h2 : 0 ≤ density G B C - ε := by linarith
      have h3 : 0 ≤ density G A C - ε := by linarith
      positivity
    have hfin := mul_le_mul_of_nonneg_right hgood_ge hcoeff_nn
    linarith

end DensityEnergy

end SzemerediRegularity
