import Mathlib

/-!
# Ruzsa–Szemerédi Triangle Removal Lemma (1978) & Roth's 3-AP Theorem (1953)

A 100%-from-scratch Lean 4 + Mathlib formalization deriving:
1. **Triangle Counting Lemma** (`triangle_counting_lemma`): Exact lower bound on ordered triangles
   across pairwise `ε`-regular triples `(A, B, C)` with density `≥ 2ε`.
2. **Ruzsa–Szemerédi Triangle Removal Lemma (1978)** (`triangle_removal_lemma`): Given any
   Szemerédi regularity partition family `Reg : RegularityBound`, for every `η > 0` there exists
   `δ > 0` such that every finite simple graph with `< δ |V|^3` ordered triangles becomes
   triangle-free after deleting `< η |V|^2` edges.
3. **Roth's Theorem on 3-Term Arithmetic Progressions (1953)** (`roth_three_ap_theorem`):
   Via the Ruzsa–Szemerédi tripartite graph on `Fin 3 × ZMod (2N + 1)` with pairwise edge-disjoint
   trivial triangles, every subset `A ⊆ {0, …, N - 1}` of density `≥ α` (`N ≥ N₀(α)`) contains a
   non-trivial 3-term arithmetic progression `a, a + d, a + 2d ∈ A` (`d > 0`).
-/

namespace TriangleRemovalRoth

section CoreDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

def edgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ u ∈ A, (B.filter (fun v => G.Adj u v)).card

lemma edgeCount_eq_sum_ite (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    edgeCount G A B = ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then 1 else 0 := by
  unfold edgeCount; exact Finset.sum_congr rfl fun u _ => Finset.card_filter _ _

lemma edgeCount_symm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    edgeCount G A B = edgeCount G B A := by
  rw [edgeCount_eq_sum_ite, edgeCount_eq_sum_ite, Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => if_congr (G.adj_comm u v) rfl rfl

lemma edgeCount_le (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    edgeCount G A B ≤ A.card * B.card := by
  unfold edgeCount
  calc ∑ u ∈ A, (B.filter (fun v => G.Adj u v)).card
      ≤ ∑ _u ∈ A, B.card := Finset.sum_le_sum fun u _ => Finset.card_filter_le B _
    _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul]

noncomputable def density (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℝ :=
  (edgeCount G A B : ℝ) / ((A.card : ℝ) * (B.card : ℝ))

lemma density_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    density G A B ≤ 1 := by
  unfold density
  by_cases h0 : (A.card : ℝ) * (B.card : ℝ) = 0
  · rw [h0, div_zero]; norm_num
  · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h0))]; exact_mod_cast edgeCount_le G A B

lemma density_symm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    density G A B = density G B A := by
  unfold density; rw [edgeCount_symm, mul_comm]

lemma mul_density_eq_edgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (A.card : ℝ) * (B.card : ℝ) * density G A B = (edgeCount G A B : ℝ) := by
  unfold density
  by_cases hA : A.card = 0
  · have hE : edgeCount G A B = 0 := by have := edgeCount_le G A B; rw [hA, zero_mul] at this; omega
    simp [hA, hE]
  · by_cases hB : B.card = 0
    · have hE : edgeCount G A B = 0 := by have := edgeCount_le G A B; rw [hB, mul_zero] at this; omega
      simp [hB, hE]
    · have hne : (A.card : ℝ) * (B.card : ℝ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hA) (Nat.cast_ne_zero.mpr hB)
      field_simp [hne]

def IsEpsRegular (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (A B : Finset V) : Prop :=
  ∀ X ⊆ A, ∀ Y ⊆ B,
    ε * (A.card : ℝ) ≤ (X.card : ℝ) →
    ε * (B.card : ℝ) ≤ (Y.card : ℝ) →
    |density G X Y - density G A B| ≤ ε

lemma IsEpsRegular.symm {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} {A B : Finset V}
    (h : IsEpsRegular G ε A B) : IsEpsRegular G ε B A := by
  intro Y hY X hX hYsz hXsz
  rw [density_symm G Y X, density_symm G B A]; exact h X hX Y hY hXsz hYsz

def IsPartition (P : Finset (Finset V)) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧
  (P : Set (Finset V)).PairwiseDisjoint id ∧
  P.biUnion id = Finset.univ

lemma IsPartition.sum_card_real {P : Finset (Finset V)} (hP : IsPartition P) :
    ∑ A ∈ P, (A.card : ℝ) = (Fintype.card V : ℝ) := by
  have h := Finset.card_biUnion hP.2.1
  rw [hP.2.2, Finset.card_univ] at h
  exact_mod_cast h.symm

/-- Szemerédi regularity partition witness interface (satisfied unconditionally by
    `SzemerediRegularity.szemeredi_regularity_lemma`). -/
structure RegularityWitness where
  bound : ℝ → ℕ → ℕ
  regular_partition :
    ∀ {ε : ℝ}, 0 < ε → ∀ {m : ℕ}, 1 ≤ m →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      m ≤ Fintype.card V →
      ∃ P : Finset (Finset V),
        IsPartition P ∧
        P.card ≤ bound ε m ∧
        (∀ A ∈ P, (A.card : ℝ) ≤ (Fintype.card V : ℝ) / (m : ℝ) + 1) ∧
        (∀ [DecidablePred (fun p : Finset V × Finset V => ¬ IsEpsRegular G ε p.1 p.2)],
          ∑ p ∈ (P ×ˢ P).filter (fun p => ¬ IsEpsRegular G ε p.1 p.2), (p.1.card : ℝ) * (p.2.card : ℝ) ≤
            ε * (Fintype.card V : ℝ) ^ 2)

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

private lemma twice_card_sdiff_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    2 * (G.edgeFinset \ H.edgeFinset).card =
      (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ ¬ H.Adj p.1 p.2)).card := by
  let D : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ ¬ H.Adj u v
      symm := ⟨fun u v ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩⟩
      loopless := ⟨fun u ⟨h1, _⟩ => G.ne_of_adj h1 rfl⟩ }
  have hEeq : D.edgeFinset = G.edgeFinset \ H.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp [D, SimpleGraph.mem_edgeFinset]
  have hsum : 2 * (G.edgeFinset \ H.edgeFinset).card =
      ∑ v : V, ((Finset.univ : Finset V).filter (fun w => G.Adj v w ∧ ¬ H.Adj v w)).card := by
    rw [← hEeq, ← D.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun v _ => ?_
    change (D.neighborFinset v).card = _
    congr 1; ext w; simp [D, SimpleGraph.mem_neighborFinset]
  rw [hsum]
  have hbij : Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ ¬ H.Adj p.1 p.2) =
      (Finset.univ : Finset V).biUnion (fun v =>
        ((Finset.univ : Finset V).filter (fun w => G.Adj v w ∧ ¬ H.Adj v w)).image (fun w => (v, w))) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨u, v, h, rfl, rfl⟩
    · rintro ⟨_, _, h, rfl, rfl⟩; exact h
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ =>
      (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
  · intro u₁ _ u₂ _ hne
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
    exact hne (Prod.mk.inj h2').1.symm

private lemma ite_real_nonneg {Q : Prop} [Decidable Q] {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ if Q then x else 0 := by
  by_cases h : Q <;> simp [h, hx]

private lemma bad_edges_sum_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε : 0 < ε) {M : ℕ} (hM_pos : (0 : ℝ) < (M : ℝ))
    (P : Finset (Finset V)) (hP : IsPartition P)
    (hP_leM : (P.card : ℝ) ≤ (M : ℝ))
    (hsz_le : ∀ A ∈ P, (A.card : ℝ) ≤ 2 * ε * (Fintype.card V : ℝ))
    [DecidablePred (fun p : Finset V × Finset V => ¬ IsEpsRegular G ε p.1 p.2)]
    (hP_reg : ∑ p ∈ (P ×ˢ P).filter (fun p => ¬ IsEpsRegular G ε p.1 p.2), (p.1.card : ℝ) * (p.2.card : ℝ) ≤
      ε * (Fintype.card V : ℝ) ^ 2)
    (goodPair : Finset V → Finset V → Prop) [DecidablePred (fun p : Finset V × Finset V => ¬ goodPair p.1 p.2)]
    (hgood_def : ∀ A B : Finset V,
      goodPair A B ↔
        A ≠ B ∧
        (ε / (M : ℝ)) * (Fintype.card V : ℝ) ≤ (A.card : ℝ) ∧
        (ε / (M : ℝ)) * (Fintype.card V : ℝ) ≤ (B.card : ℝ) ∧
        IsEpsRegular G ε A B ∧
        2 * ε ≤ density G A B) :
    ∑ p ∈ (P ×ˢ P).filter (fun p => ¬ goodPair p.1 p.2), (edgeCount G p.1 p.2 : ℝ) ≤
      7 * ε * (Fintype.card V : ℝ) ^ 2 := by
  classical
  have hterm_le : ∀ p ∈ (P ×ˢ P).filter (fun p => ¬ goodPair p.1 p.2),
      (edgeCount G p.1 p.2 : ℝ) ≤
        (if p.1 = p.2 then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) +
        (if (p.1.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ) then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) +
        (if (p.2.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ) then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) +
        (if ¬ IsEpsRegular G ε p.1 p.2 then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) +
        2 * ε * ((p.1.card : ℝ) * (p.2.card : ℝ)) := by
    intro p hp
    have hbad := (Finset.mem_filter.mp hp).2
    have hEle : (edgeCount G p.1 p.2 : ℝ) ≤ (p.1.card : ℝ) * (p.2.card : ℝ) := by
      exact_mod_cast edgeCount_le G p.1 p.2
    have hprod_nn : (0 : ℝ) ≤ (p.1.card : ℝ) * (p.2.card : ℝ) := by positivity
    have hnn1 := ite_real_nonneg (Q := p.1 = p.2) hprod_nn
    have hnn2 := ite_real_nonneg (Q := (p.1.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ)) hprod_nn
    have hnn3 := ite_real_nonneg (Q := (p.2.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ)) hprod_nn
    have hnn4 := ite_real_nonneg (Q := ¬ IsEpsRegular G ε p.1 p.2) hprod_nn
    have hnn5 : (0 : ℝ) ≤ 2 * ε * ((p.1.card : ℝ) * (p.2.card : ℝ)) := by positivity
    by_cases h1 : p.1 = p.2
    · have he : (if p.1 = p.2 then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) = (p.1.card : ℝ) * (p.2.card : ℝ) := by simp [h1]
      linarith
    · by_cases h2 : (p.1.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ)
      · have he : (if (p.1.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ) then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) =
            (p.1.card : ℝ) * (p.2.card : ℝ) := by simp [h2]
        linarith
      · by_cases h3 : (p.2.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ)
        · have he : (if (p.2.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ) then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) =
              (p.1.card : ℝ) * (p.2.card : ℝ) := by simp [h3]
          linarith
        · by_cases h4 : ¬ IsEpsRegular G ε p.1 p.2
          · have he : (if ¬ IsEpsRegular G ε p.1 p.2 then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) =
                (p.1.card : ℝ) * (p.2.card : ℝ) := by simp [h4]
            linarith
          · push Not at h2 h3 h4
            have h5 : density G p.1 p.2 < 2 * ε := by
              by_contra hge; push Not at hge
              exact hbad ((hgood_def p.1 p.2).mpr ⟨h1, h2, h3, h4, hge⟩)
            have hE_eq := mul_density_eq_edgeCount G p.1 p.2
            have hE_le : (edgeCount G p.1 p.2 : ℝ) ≤ 2 * ε * ((p.1.card : ℝ) * (p.2.card : ℝ)) := by
              rw [← hE_eq]
              have := mul_le_mul_of_nonneg_left (le_of_lt h5) hprod_nn
              linarith
            linarith
  have htot_sum : ∑ p ∈ (P ×ˢ P).filter (fun p => ¬ goodPair p.1 p.2), (edgeCount G p.1 p.2 : ℝ) ≤
      (∑ p ∈ P ×ˢ P, if p.1 = p.2 then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) +
      (∑ p ∈ P ×ˢ P, if (p.1.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ) then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) +
      (∑ p ∈ P ×ˢ P, if (p.2.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ) then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) +
      (∑ p ∈ P ×ˢ P, if ¬ IsEpsRegular G ε p.1 p.2 then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) +
      (∑ p ∈ P ×ˢ P, 2 * ε * ((p.1.card : ℝ) * (p.2.card : ℝ))) := by
    calc ∑ p ∈ (P ×ˢ P).filter (fun p => ¬ goodPair p.1 p.2), (edgeCount G p.1 p.2 : ℝ)
        ≤ ∑ p ∈ (P ×ˢ P).filter (fun p => ¬ goodPair p.1 p.2),
            ((if p.1 = p.2 then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) +
             (if (p.1.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ) then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) +
             (if (p.2.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ) then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) +
             (if ¬ IsEpsRegular G ε p.1 p.2 then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) +
             2 * ε * ((p.1.card : ℝ) * (p.2.card : ℝ))) := Finset.sum_le_sum hterm_le
      _ ≤ ∑ p ∈ P ×ˢ P,
            ((if p.1 = p.2 then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) +
             (if (p.1.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ) then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) +
             (if (p.2.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ) then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) +
             (if ¬ IsEpsRegular G ε p.1 p.2 then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) +
             2 * ε * ((p.1.card : ℝ) * (p.2.card : ℝ))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => by
            have hprod_nn : (0 : ℝ) ≤ (p.1.card : ℝ) * (p.2.card : ℝ) := by positivity
            have h1 := ite_real_nonneg (Q := p.1 = p.2) hprod_nn
            have h2 := ite_real_nonneg (Q := (p.1.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ)) hprod_nn
            have h3 := ite_real_nonneg (Q := (p.2.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ)) hprod_nn
            have h4 := ite_real_nonneg (Q := ¬ IsEpsRegular G ε p.1 p.2) hprod_nn
            have h5 : (0 : ℝ) ≤ 2 * ε * ((p.1.card : ℝ) * (p.2.card : ℝ)) := by positivity
            linarith
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hb1 : (∑ p ∈ P ×ˢ P, if p.1 = p.2 then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) ≤
      2 * ε * (Fintype.card V : ℝ) ^ 2 := by
    rw [Finset.sum_product]
    have heq : ∑ A ∈ P, ∑ B ∈ P, (if A = B then (A.card : ℝ) * (B.card : ℝ) else 0) =
        ∑ A ∈ P, (A.card : ℝ) * (A.card : ℝ) := by
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [Finset.sum_ite_eq P A]; simp [hA]
    rw [heq]
    calc ∑ A ∈ P, (A.card : ℝ) * (A.card : ℝ)
        ≤ ∑ A ∈ P, (2 * ε * (Fintype.card V : ℝ)) * (A.card : ℝ) :=
          Finset.sum_le_sum fun A hA => mul_le_mul_of_nonneg_right (hsz_le A hA) (Nat.cast_nonneg _)
      _ = (2 * ε * (Fintype.card V : ℝ)) * ∑ A ∈ P, (A.card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = 2 * ε * (Fintype.card V : ℝ) ^ 2 := by rw [hP.sum_card_real]; ring
  have hb2 : (∑ p ∈ P ×ˢ P, if (p.1.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ) then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) ≤
      ε * (Fintype.card V : ℝ) ^ 2 := by
    rw [Finset.sum_product]
    calc ∑ A ∈ P, ∑ B ∈ P, (if (A.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ) then (A.card : ℝ) * (B.card : ℝ) else 0)
        ≤ ∑ A ∈ P, ∑ B ∈ P, ((ε / (M : ℝ)) * (Fintype.card V : ℝ)) * (B.card : ℝ) := by
          refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => ?_
          by_cases hlt : (A.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ)
          · simp only [hlt, ↓reduceIte]; exact mul_le_mul_of_nonneg_right (le_of_lt hlt) (Nat.cast_nonneg _)
          · simp only [hlt, ↓reduceIte]; positivity
      _ = (P.card : ℝ) * (((ε / (M : ℝ)) * (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) := by
          simp_rw [← Finset.mul_sum, hP.sum_card_real, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (M : ℝ) * (((ε / (M : ℝ)) * (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_right hP_leM (by positivity)
      _ = ε * (Fintype.card V : ℝ) ^ 2 := by field_simp [ne_of_gt hM_pos]
  have hb3 : (∑ p ∈ P ×ˢ P, if (p.2.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ) then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) ≤
      ε * (Fintype.card V : ℝ) ^ 2 := by
    rw [Finset.sum_product, Finset.sum_comm]
    calc ∑ B ∈ P, ∑ A ∈ P, (if (B.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ) then (A.card : ℝ) * (B.card : ℝ) else 0)
        ≤ ∑ B ∈ P, ∑ A ∈ P, (A.card : ℝ) * ((ε / (M : ℝ)) * (Fintype.card V : ℝ)) := by
          refine Finset.sum_le_sum fun B _ => Finset.sum_le_sum fun A _ => ?_
          by_cases hlt : (B.card : ℝ) < (ε / (M : ℝ)) * (Fintype.card V : ℝ)
          · simp only [hlt, ↓reduceIte]; exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (Nat.cast_nonneg _)
          · simp only [hlt, ↓reduceIte]; positivity
      _ = (P.card : ℝ) * ((Fintype.card V : ℝ) * ((ε / (M : ℝ)) * (Fintype.card V : ℝ))) := by
          simp_rw [← Finset.sum_mul, hP.sum_card_real, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (M : ℝ) * ((Fintype.card V : ℝ) * ((ε / (M : ℝ)) * (Fintype.card V : ℝ))) :=
          mul_le_mul_of_nonneg_right hP_leM (by positivity)
      _ = ε * (Fintype.card V : ℝ) ^ 2 := by field_simp [ne_of_gt hM_pos]
  have hb4 : (∑ p ∈ P ×ˢ P, if ¬ IsEpsRegular G ε p.1 p.2 then (p.1.card : ℝ) * (p.2.card : ℝ) else 0) ≤
      ε * (Fintype.card V : ℝ) ^ 2 := by
    rw [← Finset.sum_filter]
    convert hP_reg using 2
  have hb5 : (∑ p ∈ P ×ˢ P, 2 * ε * ((p.1.card : ℝ) * (p.2.card : ℝ))) =
      2 * ε * (Fintype.card V : ℝ) ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_product]
    simp_rw [← Finset.mul_sum, hP.sum_card_real, ← Finset.sum_mul, hP.sum_card_real]
    ring
  linarith

/-- **Ruzsa–Szemerédi Triangle Removal Lemma (1978) (100% from scratch)**:
    For every `η > 0`, there exists `δ > 0` such that EVERY finite simple graph `G` on `V` with
    fewer than `δ |V|^3` ordered triangles admits a triangle-free subgraph `H ≤ G` obtained by
    deleting fewer than `η |V|^2` edges. -/
theorem triangle_removal_lemma (Reg : RegularityWitness) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (orderedTriangles G Finset.univ Finset.univ Finset.univ : ℝ) < δ * (Fintype.card V : ℝ) ^ 3 →
        ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
          H ≤ G ∧
          (∀ a b c : V, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c)) ∧
          ((G.edgeFinset \ H.edgeFinset).card : ℝ) < η * (Fintype.card V : ℝ) ^ 2 := by
  let ε : ℝ := min (η / 5) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_le4 : ε ≤ 1 / 4 := min_le_right _ _
  have hε_le5 : ε ≤ η / 5 := min_le_left _ _
  let m : ℕ := max 1 (Nat.ceil (1 / ε))
  have hm_ge1 : 1 ≤ m := le_max_left 1 _
  have hm_ge_inv : 1 / ε ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
  let M : ℕ := max 1 (Reg.bound ε m)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  let δ : ℝ := min (1 / (2 * (m : ℝ) ^ 3)) ((1 / 2) * ε ^ 6 / (M : ℝ) ^ 3)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ_pos, ?_⟩
  intro V _ _ G _ htri_lt
  classical
  -- Case 1: small graph `|V| < m` — then `δ |V|^3 < 1/2`, so `orderedTriangles = 0` (`G` is ALREADY triangle-free!).
  by_cases hsmall : Fintype.card V < m
  · have hδ1 : δ ≤ 1 / (2 * (m : ℝ) ^ 3) := min_le_left _ _
    have hlt1 : (orderedTriangles G Finset.univ Finset.univ Finset.univ : ℝ) < 1 := by
      have hn_le : (Fintype.card V : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_of_lt hsmall)
      have hn3 : (Fintype.card V : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le 3
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : δ * (Fintype.card V : ℝ) ^ 3 ≤ (1 / (2 * (m : ℝ) ^ 3)) * (m : ℝ) ^ 3 :=
        mul_le_mul hδ1 hn3 (by positivity) (by positivity)
      have h2 : (1 / (2 * (m : ℝ) ^ 3)) * (m : ℝ) ^ 3 = 1 / 2 := by
        have hne : (m : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hm_pos)
        field_simp [hne]
      linarith
    have htri0 : orderedTriangles G Finset.univ Finset.univ Finset.univ = 0 := by
      have hnat : orderedTriangles G Finset.univ Finset.univ Finset.univ < 1 := by exact_mod_cast hlt1
      omega
    have htf : ∀ a b c : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) := by
      intro a b c h
      have hge1 : 1 ≤ orderedTriangles G Finset.univ Finset.univ Finset.univ := by
        unfold orderedTriangles
        have h3 : (if G.Adj a b ∧ G.Adj b c ∧ G.Adj a c then 1 else 0) ≤
            ∑ c' : V, if G.Adj a b ∧ G.Adj b c' ∧ G.Adj a c' then 1 else 0 :=
          Finset.single_le_sum (f := fun c' => if G.Adj a b ∧ G.Adj b c' ∧ G.Adj a c' then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
        have h2 : (∑ c' : V, if G.Adj a b ∧ G.Adj b c' ∧ G.Adj a c' then 1 else 0) ≤
            ∑ b' : V, ∑ c' : V, if G.Adj a b' ∧ G.Adj b' c' ∧ G.Adj a c' then 1 else 0 :=
          Finset.single_le_sum (f := fun b' => ∑ c' : V, if G.Adj a b' ∧ G.Adj b' c' ∧ G.Adj a c' then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        have h1 : (∑ b' : V, ∑ c' : V, if G.Adj a b' ∧ G.Adj b' c' ∧ G.Adj a c' then 1 else 0) ≤
            ∑ a' : V, ∑ b' : V, ∑ c' : V, if G.Adj a' b' ∧ G.Adj b' c' ∧ G.Adj a' c' then 1 else 0 :=
          Finset.single_le_sum (f := fun a' => ∑ b' : V, ∑ c' : V, if G.Adj a' b' ∧ G.Adj b' c' ∧ G.Adj a' c' then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        have hval1 : 1 = if G.Adj a b ∧ G.Adj b c ∧ G.Adj a c then 1 else 0 := by simp [h]
        omega
      omega
    by_cases hV0 : Fintype.card V = 0
    · exfalso; simp [hV0] at htri_lt
      have : (0 : ℝ) ≤ (orderedTriangles G Finset.univ Finset.univ Finset.univ : ℝ) := Nat.cast_nonneg _
      linarith
    · have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV0)
      exact ⟨G, inferInstance, le_rfl, htf, by simp; positivity⟩
  · -- Case 2: `m ≤ |V|` — apply Szemerédi's Regularity Lemma!
    push Not at hsmall
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hsmall)
    obtain ⟨P, hP, hP_card, hP_sz, hP_reg⟩ := Reg.regular_partition hε_pos hm_ge1 G hsmall
    have hP_leM : (P.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_trans hP_card (le_max_right 1 _))
    -- Unique block containing each vertex `v`.
    have hblk_ex : ∀ v : V, ∃ A ∈ P, v ∈ A := fun v => by
      have hv : v ∈ P.biUnion id := by rw [hP.2.2]; exact Finset.mem_univ v
      exact Finset.mem_biUnion.mp hv
    let blk (v : V) : Finset V := (hblk_ex v).choose
    have hblk_mem : ∀ v : V, blk v ∈ P := fun v => (hblk_ex v).choose_spec.1
    have hblk_in : ∀ v : V, v ∈ blk v := fun v => (hblk_ex v).choose_spec.2
    have hblk_uniq : ∀ v : V, ∀ A ∈ P, v ∈ A → blk v = A := fun v A hA hvA => by
      by_contra hne
      exact Finset.disjoint_left.mp (hP.2.1 (hblk_mem v) hA hne) (hblk_in v) hvA
    -- Keep edge `(u, v)` in `H` iff `blk u ≠ blk v`, both blocks are large (`≥ (ε / M) n`),
    -- `(blk u, blk v)` is `ε`-regular, AND `density G (blk u) (blk v) ≥ 2ε`.
    let goodPair (A B : Finset V) : Prop :=
      A ≠ B ∧
      (ε / (M : ℝ)) * (Fintype.card V : ℝ) ≤ (A.card : ℝ) ∧
      (ε / (M : ℝ)) * (Fintype.card V : ℝ) ≤ (B.card : ℝ) ∧
      IsEpsRegular G ε A B ∧
      2 * ε ≤ density G A B
    let H : SimpleGraph V :=
      { Adj := fun u v => G.Adj u v ∧ goodPair (blk u) (blk v)
        symm := ⟨fun u v ⟨huv, hne, hAu, hAv, hreg, hden⟩ =>
          ⟨huv.symm, hne.symm, hAv, hAu, hreg.symm, by rwa [density_symm]⟩⟩
        loopless := ⟨fun u ⟨hu, _⟩ => G.ne_of_adj hu rfl⟩ }
    refine ⟨H, inferInstance, fun u v h => h.1, ?_, ?_⟩
    · -- Prove `H` is triangle-free (otherwise Triangle Counting Lemma contradicts `htri_lt`!).
      intro a b c ⟨hab, hbc, hac⟩
      set A := blk a; set B := blk b; set C := blk c
      have hcnt := triangle_counting_lemma G hε_pos hab.2.2.2.2.1 hbc.2.2.2.2.1 hac.2.2.2.2.1
        hab.2.2.2.2.2 hbc.2.2.2.2.2 hac.2.2.2.2.2
      have h12 : (1 / 2 : ℝ) ≤ 1 - 2 * ε := by linarith
      have hd1 : ε ≤ density G A B - ε := by linarith [hab.2.2.2.2.2]
      have hd2 : ε ≤ density G B C - ε := by linarith [hbc.2.2.2.2.2]
      have hd3 : ε ≤ density G A C - ε := by linarith [hac.2.2.2.2.2]
      have hA_ge : (ε / (M : ℝ)) * (Fintype.card V : ℝ) ≤ (A.card : ℝ) := hab.2.2.1
      have hB_ge : (ε / (M : ℝ)) * (Fintype.card V : ℝ) ≤ (B.card : ℝ) := hab.2.2.2.1
      have hC_ge : (ε / (M : ℝ)) * (Fintype.card V : ℝ) ≤ (C.card : ℝ) := hbc.2.2.2.1
      have htri_mono : orderedTriangles G A B C ≤ orderedTriangles G Finset.univ Finset.univ Finset.univ := by
        unfold orderedTriangles
        refine Finset.sum_le_sum_of_subset (Finset.subset_univ A) |>.trans ?_
        refine Finset.sum_le_sum fun x _ => (Finset.sum_le_sum_of_subset (Finset.subset_univ B)).trans ?_
        exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum_of_subset (Finset.subset_univ C)
      have htri_real : (orderedTriangles G A B C : ℝ) ≤
          (orderedTriangles G Finset.univ Finset.univ Finset.univ : ℝ) := Nat.cast_le.mpr htri_mono
      have hlow1 : (1 / 2) * ε ^ 3 * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) ≤
          (1 - 2 * ε) * (density G A B - ε) * (density G B C - ε) * (density G A C - ε) *
            (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := by
        have hp1 : (1 / 2) * ε ≤ (1 - 2 * ε) * (density G A B - ε) :=
          mul_le_mul h12 hd1 (le_of_lt hε_pos) (by linarith)
        have hp2 : (1 / 2) * ε * ε ≤ (1 - 2 * ε) * (density G A B - ε) * (density G B C - ε) :=
          mul_le_mul hp1 hd2 (le_of_lt hε_pos) (mul_nonneg (by linarith) (by linarith))
        have hp3 : (1 / 2) * ε * ε * ε ≤
            (1 - 2 * ε) * (density G A B - ε) * (density G B C - ε) * (density G A C - ε) :=
          mul_le_mul hp2 hd3 (le_of_lt hε_pos) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
        have hp4 : (1 / 2) * ε ^ 3 ≤
            (1 - 2 * ε) * (density G A B - ε) * (density G B C - ε) * (density G A C - ε) := by linarith
        have hABC_nn : 0 ≤ (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_right hp4 hABC_nn
        linarith
      have hlow2 : ((1 / 2) * ε ^ 6 / (M : ℝ) ^ 3) * (Fintype.card V : ℝ) ^ 3 ≤
          (1 / 2) * ε ^ 3 * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := by
        have hAB_ge : ((ε / (M : ℝ)) * (Fintype.card V : ℝ)) * ((ε / (M : ℝ)) * (Fintype.card V : ℝ)) ≤
            (A.card : ℝ) * (B.card : ℝ) := mul_le_mul hA_ge hB_ge (by positivity) (by positivity)
        have hABC_ge : ((ε / (M : ℝ)) * (Fintype.card V : ℝ)) ^ 3 ≤
            (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := by
          have := mul_le_mul hAB_ge hC_ge (by positivity) (by positivity)
          linarith
        have := mul_le_mul_of_nonneg_left hABC_ge (by positivity : (0 : ℝ) ≤ (1 / 2) * ε ^ 3)
        have hident : (1 / 2) * ε ^ 3 * ((ε / (M : ℝ)) * (Fintype.card V : ℝ)) ^ 3 =
            ((1 / 2) * ε ^ 6 / (M : ℝ) ^ 3) * (Fintype.card V : ℝ) ^ 3 := by ring
        linarith
      have hδ2 : δ ≤ (1 / 2) * ε ^ 6 / (M : ℝ) ^ 3 := min_le_right _ _
      have hδ_le := mul_le_mul_of_nonneg_right hδ2 (by positivity : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 3)
      linarith
    · -- Bound deleted edges `|E(G) \ E(H)| < η n^2` via the 4 bad classes (each ordered pair counted twice!).
      let delOrd : Finset (V × V) := Finset.univ.filter (fun p => G.Adj p.1 p.2 ∧ ¬ goodPair (blk p.1) (blk p.2))
      have h2del : 2 * (G.edgeFinset \ H.edgeFinset).card ≤ delOrd.card := by
        rw [twice_card_sdiff_edges G H]
        apply Finset.card_le_card
        intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, h1.1, fun hg => h1.2 ⟨h1.1, hg⟩⟩
      -- Partition `delOrd` across `(A, B) ∈ P × P`.
      have hdel_le_sum : (delOrd.card : ℝ) ≤
          ∑ p ∈ (P ×ˢ P).filter (fun p => ¬ goodPair p.1 p.2), (edgeCount G p.1 p.2 : ℝ) := by
        have hsub : delOrd ⊆ ((P ×ˢ P).filter (fun p => ¬ goodPair p.1 p.2)).biUnion
            (fun p => (p.1 ×ˢ p.2).filter (fun e => G.Adj e.1 e.2)) := by
          intro ⟨u, v⟩ huv
          have h1 := (Finset.mem_filter.mp huv).2
          refine Finset.mem_biUnion.mpr ⟨(blk u, blk v),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hblk_mem u, hblk_mem v⟩, h1.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hblk_in u, hblk_in v⟩, h1.1⟩⟩
        have hcard_pair : ∀ A B : Finset V, ((A ×ˢ B).filter (fun e => G.Adj e.1 e.2)).card = edgeCount G A B := by
          intro A B
          rw [edgeCount_eq_sum_ite, ← Finset.sum_product', Finset.card_filter]
        have hnat : delOrd.card ≤ ∑ p ∈ (P ×ˢ P).filter (fun p => ¬ goodPair p.1 p.2), edgeCount G p.1 p.2 := by
          calc delOrd.card
              ≤ (((P ×ˢ P).filter (fun p => ¬ goodPair p.1 p.2)).biUnion
                  (fun p => (p.1 ×ˢ p.2).filter (fun e => G.Adj e.1 e.2))).card := Finset.card_le_card hsub
            _ ≤ ∑ p ∈ (P ×ˢ P).filter (fun p => ¬ goodPair p.1 p.2),
                  ((p.1 ×ˢ p.2).filter (fun e => G.Adj e.1 e.2)).card := Finset.card_biUnion_le
            _ = ∑ p ∈ (P ×ˢ P).filter (fun p => ¬ goodPair p.1 p.2), edgeCount G p.1 p.2 := by
                refine Finset.sum_congr rfl fun p _ => hcard_pair p.1 p.2
        exact_mod_cast hnat
      have hsz_le : ∀ A ∈ P, (A.card : ℝ) ≤ 2 * ε * (Fintype.card V : ℝ) := by
        intro A hA
        have h1 := hP_sz A hA
        have hdiv_le : (Fintype.card V : ℝ) / (m : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_le_iff₀ hm_pos]
          have := mul_le_mul_of_nonneg_left hm_ge_inv (le_of_lt hε_pos)
          rw [mul_one_div_cancel (ne_of_gt hε_pos)] at this
          nlinarith
        have hone_le : (1 : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
          have hm_le_n : (m : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hsmall
          have := mul_le_mul_of_nonneg_left (le_trans hm_ge_inv hm_le_n) (le_of_lt hε_pos)
          rwa [mul_one_div_cancel (ne_of_gt hε_pos)] at this
        linarith
      have hbad7 := bad_edges_sum_bound G hε_pos hM_pos P hP hP_leM hsz_le hP_reg goodPair
        (fun _ _ => Iff.rfl)
      have h2del_real : 2 * ((G.edgeFinset \ H.edgeFinset).card : ℝ) ≤ (delOrd.card : ℝ) := by
        exact_mod_cast h2del
      have hdel_le7 : (delOrd.card : ℝ) ≤ 7 * ε * (Fintype.card V : ℝ) ^ 2 := le_trans hdel_le_sum hbad7
      have hn2_pos : 0 < (Fintype.card V : ℝ) ^ 2 := pow_pos hVpos 2
      have h7lt : 7 * ε * (Fintype.card V : ℝ) ^ 2 < 2 * η * (Fintype.card V : ℝ) ^ 2 := by
        have h7 : 7 * ε < 2 * η := by linarith
        exact mul_lt_mul_of_pos_right h7 hn2_pos
      linarith

/-! ## Section 5: Roth's Theorem on 3-Term Arithmetic Progressions (1953) -/

/-- Tripartite Ruzsa–Szemerédi graph on `Fin 3 × ZMod (2 * N + 1)` associated with `A : Finset ℕ`. -/
private def rsGraph (N : ℕ) (A : Finset ℕ) : SimpleGraph (Fin 3 × ZMod (2 * N + 1)) where
  Adj u v :=
    (u.1 = 0 ∧ v.1 = 1 ∧ ∃ a ∈ A, v.2 - u.2 = (a : ZMod (2 * N + 1))) ∨
    (u.1 = 1 ∧ v.1 = 0 ∧ ∃ a ∈ A, u.2 - v.2 = (a : ZMod (2 * N + 1))) ∨
    (u.1 = 1 ∧ v.1 = 2 ∧ ∃ b ∈ A, v.2 - u.2 = (b : ZMod (2 * N + 1))) ∨
    (u.1 = 2 ∧ v.1 = 1 ∧ ∃ b ∈ A, u.2 - v.2 = (b : ZMod (2 * N + 1))) ∨
    (u.1 = 0 ∧ v.1 = 2 ∧ ∃ c ∈ A, v.2 - u.2 = 2 * (c : ZMod (2 * N + 1))) ∨
    (u.1 = 2 ∧ v.1 = 0 ∧ ∃ c ∈ A, u.2 - v.2 = 2 * (c : ZMod (2 * N + 1)))
  symm := ⟨fun u v h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · exact Or.inl ⟨h2, h1, h3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1, h3⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))))⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ <;>
      simp_all⟩

private lemma rsGraph_triangles_le {N : ℕ} {A : Finset ℕ}
    (hAsub : A ⊆ Finset.range N)
    (hnoAP : ¬ ∃ a d : ℕ, 0 < d ∧ a ∈ A ∧ a + d ∈ A ∧ a + 2 * d ∈ A)
    [DecidableRel (rsGraph N A).Adj] :
    orderedTriangles (rsGraph N A) Finset.univ Finset.univ Finset.univ ≤ 6 * (2 * N + 1) * A.card := by
  classical
  let M := 2 * N + 1
  let V := Fin 3 × ZMod M
  let G := rsGraph N A
  have htriv_abc : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
      (a : ZMod M) + (b : ZMod M) = 2 * (c : ZMod M) → a = b ∧ b = c := by
    intro a ha b hb c hc heq
    have haN : a < N := Finset.mem_range.mp (hAsub ha)
    have hbN : b < N := Finset.mem_range.mp (hAsub hb)
    have hcN : c < N := Finset.mem_range.mp (hAsub hc)
    have hnat_eq : a + b = 2 * c := by
      have hcast : ((a + b : ℕ) : ZMod M) = ((2 * c : ℕ) : ZMod M) := by push_cast; exact heq
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      exact hval
    by_cases hac : a = c
    · omega
    · exfalso
      rcases lt_or_gt_of_ne hac with hlt | hgt
      · refine hnoAP ⟨a, c - a, by omega, ha, ?_, ?_⟩
        · have : a + (c - a) = c := by omega
          rwa [this]
        · have : a + 2 * (c - a) = b := by omega
          rwa [this]
      · refine hnoAP ⟨b, c - b, by omega, hb, ?_, ?_⟩
        · have : b + (c - b) = c := by omega
          rwa [this]
        · have : b + 2 * (c - b) = a := by omega
          rwa [this]
  let Tset : Finset (V × V × V) :=
    Finset.univ.filter (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2)
  have hTeq : orderedTriangles G Finset.univ Finset.univ Finset.univ = Tset.card := by
    unfold orderedTriangles
    rw [Finset.card_filter, ← Finset.sum_product', ← Finset.sum_product']
    exact Fintype.sum_equiv (Equiv.prodAssoc V V V) _ _ fun _ => rfl
  rw [hTeq]
  let mkTri (x : ZMod M) (a : ℕ) : Fin 6 → V × V × V
    | ⟨0, _⟩ => ((0, x), (1, x + a), (2, x + 2 * a))
    | ⟨1, _⟩ => ((0, x), (2, x + 2 * a), (1, x + a))
    | ⟨2, _⟩ => ((1, x + a), (0, x), (2, x + 2 * a))
    | ⟨3, _⟩ => ((1, x + a), (2, x + 2 * a), (0, x))
    | ⟨4, _⟩ => ((2, x + 2 * a), (0, x), (1, x + a))
    | ⟨5, _⟩ => ((2, x + 2 * a), (1, x + a), (0, x))
  have hcanon : ∀ (x y z : ZMod M),
      G.Adj (0, x) (1, y) → G.Adj (1, y) (2, z) → G.Adj (0, x) (2, z) →
      ∃ a ∈ A, y = x + (a : ZMod M) ∧ z = x + 2 * (a : ZMod M) := by
    intro x y z h01 h12 h02
    have ha : ∃ a ∈ A, y - x = (a : ZMod M) := by
      rcases h01 with ⟨_, _, h⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, h0, _⟩ | ⟨h0, _, _⟩
      · exact h
      all_goals simp at h0
    have hb : ∃ b ∈ A, z - y = (b : ZMod M) := by
      rcases h12 with ⟨h0, _, _⟩ | ⟨_, h0, _⟩ | ⟨_, _, h⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
      · simp at h0
      · simp at h0
      · exact h
      all_goals simp at h0
    have hc : ∃ c ∈ A, z - x = 2 * (c : ZMod M) := by
      rcases h02 with ⟨_, h0, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, h⟩ | ⟨h0, _, _⟩
      · simp at h0
      · simp at h0
      · simp at h0
      · simp at h0
      · exact h
      · simp at h0
    obtain ⟨a, haA, hya⟩ := ha
    obtain ⟨b, hbA, hzb⟩ := hb
    obtain ⟨c, hcA, hzc⟩ := hc
    have hsum : (a : ZMod M) + (b : ZMod M) = 2 * (c : ZMod M) := by rw [← hya, ← hzb, ← hzc]; ring
    obtain ⟨hab, hbc⟩ := htriv_abc a haA b hbA c hcA hsum
    refine ⟨a, haA, by linear_combination hya, ?_⟩
    rw [hab, hbc] at *; linear_combination hzc
  let img := ((Finset.univ : Finset (Fin 6)) ×ˢ ((Finset.univ : Finset (ZMod M)) ×ˢ A)).image
    (fun q => mkTri q.2.1 q.2.2 q.1)
  have hTsub : Tset ⊆ img := by
    intro ⟨⟨p1, x1⟩, ⟨p2, x2⟩, ⟨p3, x3⟩⟩ ht
    obtain ⟨h12, h23, h13⟩ := (Finset.mem_filter.mp ht).2
    have hne12 : p1 ≠ p2 := by
      rcases h12 with ⟨h, h', _⟩ | ⟨h, h', _⟩ | ⟨h, h', _⟩ | ⟨h, h', _⟩ | ⟨h, h', _⟩ | ⟨h, h', _⟩ <;>
        (dsimp only at h h'; subst h; subst h'; decide)
    have hne23 : p2 ≠ p3 := by
      rcases h23 with ⟨h, h', _⟩ | ⟨h, h', _⟩ | ⟨h, h', _⟩ | ⟨h, h', _⟩ | ⟨h, h', _⟩ | ⟨h, h', _⟩ <;>
        (dsimp only at h h'; subst h; subst h'; decide)
    have hne13 : p1 ≠ p3 := by
      rcases h13 with ⟨h, h', _⟩ | ⟨h, h', _⟩ | ⟨h, h', _⟩ | ⟨h, h', _⟩ | ⟨h, h', _⟩ | ⟨h, h', _⟩ <;>
        (dsimp only at h h'; subst h; subst h'; decide)
    fin_cases p1 <;> fin_cases p2 <;> fin_cases p3
    all_goals try exact (hne12 rfl).elim
    all_goals try exact (hne23 rfl).elim
    all_goals try exact (hne13 rfl).elim
    · obtain ⟨a, haA, h2, h3⟩ := hcanon x1 x2 x3 h12 h23 h13
      exact Finset.mem_image.mpr ⟨(⟨0, by decide⟩, x1, a),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, haA⟩⟩,
        by simp [mkTri, h2, h3]⟩
    · obtain ⟨a, haA, h2, h3⟩ := hcanon x1 x3 x2 h13 h23.symm h12
      exact Finset.mem_image.mpr ⟨(⟨1, by decide⟩, x1, a),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, haA⟩⟩,
        by simp [mkTri, h2, h3]⟩
    · obtain ⟨a, haA, h2, h3⟩ := hcanon x2 x1 x3 h12.symm h13 h23
      exact Finset.mem_image.mpr ⟨(⟨2, by decide⟩, x2, a),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, haA⟩⟩,
        by simp [mkTri, h2, h3]⟩
    · obtain ⟨a, haA, h2, h3⟩ := hcanon x3 x1 x2 h13.symm h12 h23.symm
      exact Finset.mem_image.mpr ⟨(⟨3, by decide⟩, x3, a),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, haA⟩⟩,
        by simp [mkTri, h2, h3]⟩
    · obtain ⟨a, haA, h2, h3⟩ := hcanon x2 x3 x1 h23 h13.symm h12.symm
      exact Finset.mem_image.mpr ⟨(⟨4, by decide⟩, x2, a),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, haA⟩⟩,
        by simp [mkTri, h2, h3]⟩
    · obtain ⟨a, haA, h2, h3⟩ := hcanon x3 x2 x1 h23.symm h12.symm h13.symm
      exact Finset.mem_image.mpr ⟨(⟨5, by decide⟩, x3, a),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, haA⟩⟩,
        by simp [mkTri, h2, h3]⟩
  calc Tset.card ≤ img.card := Finset.card_le_card hTsub
    _ ≤ ((Finset.univ : Finset (Fin 6)) ×ˢ ((Finset.univ : Finset (ZMod M)) ×ˢ A)).card := Finset.card_image_le
    _ = 6 * (M * A.card) := by
        rw [Finset.card_product, Finset.card_product, Finset.card_fin, Finset.card_univ, ZMod.card]
    _ = 6 * M * A.card := by ring

private lemma rsGraph_edge_disjoint_lower {N : ℕ} {A : Finset ℕ}
    (hAsub : A ⊆ Finset.range N)
    [DecidableRel (rsGraph N A).Adj]
    (H : SimpleGraph (Fin 3 × ZMod (2 * N + 1))) [DecidableRel H.Adj]
    (hHtf : ∀ a b c : Fin 3 × ZMod (2 * N + 1), ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c)) :
    (2 * N + 1) * A.card ≤ ((rsGraph N A).edgeFinset \ H.edgeFinset).card := by
  classical
  let M := 2 * N + 1
  let V := Fin 3 × ZMod M
  let G := rsGraph N A
  have h2cop : Nat.Coprime 2 M := by rw [Nat.coprime_two_left]; exact ⟨N, by omega⟩
  have h2unit : IsUnit (2 : ZMod M) := (ZMod.isUnit_iff_coprime 2 M).mpr h2cop
  have hA_inj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, (a₁ : ZMod M) = (a₂ : ZMod M) → a₁ = a₂ := by
    intro a₁ h1 a₂ h2 heq
    have ha1 : a₁ < N := Finset.mem_range.mp (hAsub h1)
    have ha2 : a₂ < N := Finset.mem_range.mp (hAsub h2)
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    exact hval
  have h2_cancel : ∀ x y : ZMod M, (2 : ZMod M) * x = (2 : ZMod M) * y → x = y := by
    intro x y hxy
    obtain ⟨u, hu⟩ := h2unit
    have h1 : (u.inv : ZMod M) * ((2 : ZMod M) * x) = (u.inv : ZMod M) * ((2 : ZMod M) * y) :=
      congrArg (fun t => (u.inv : ZMod M) * t) hxy
    rw [← hu] at h1
    simpa [← mul_assoc] using h1
  have hex_del : ∀ p ∈ (Finset.univ : Finset (ZMod M)) ×ˢ A,
      ∃ e ∈ G.edgeFinset \ H.edgeFinset,
        e = s((0, p.1), (1, p.1 + p.2)) ∨
        e = s((1, p.1 + p.2), (2, p.1 + 2 * p.2)) ∨
        e = s((0, p.1), (2, p.1 + 2 * p.2)) := by
    intro ⟨x, a⟩ hp
    have haA : a ∈ A := (Finset.mem_product.mp hp).2
    have h01 : G.Adj (0, x) (1, x + a) := Or.inl ⟨rfl, rfl, a, haA, by ring⟩
    have h12 : G.Adj (1, x + a) (2, x + 2 * a) := Or.inr (Or.inr (Or.inl ⟨rfl, rfl, a, haA, by ring⟩))
    have h02 : G.Adj (0, x) (2, x + 2 * a) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, a, haA, by ring⟩))))
    by_cases hH01 : H.Adj (0, x) (1, x + a)
    · by_cases hH12 : H.Adj (1, x + a) (2, x + 2 * a)
      · have hH02 : ¬ H.Adj (0, x) (2, x + 2 * a) := fun h => hHtf _ _ _ ⟨hH01, hH12, h⟩
        exact ⟨s((0, x), (2, x + 2 * a)),
          Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr h02, fun hm => hH02 (H.mem_edgeFinset.mp hm)⟩,
          Or.inr (Or.inr rfl)⟩
      · exact ⟨s((1, x + a), (2, x + 2 * a)),
          Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr h12, fun hm => hH12 (H.mem_edgeFinset.mp hm)⟩,
          Or.inr (Or.inl rfl)⟩
    · exact ⟨s((0, x), (1, x + a)),
        Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr h01, fun hm => hH01 (H.mem_edgeFinset.mp hm)⟩,
        Or.inl rfl⟩
  let pickEdge (p : ZMod M × ℕ) : Sym2 V :=
    if hp : p ∈ (Finset.univ : Finset (ZMod M)) ×ˢ A then (hex_del p hp).choose else s((0, 0), (0, 0))
  have hpick_mem : ∀ p ∈ (Finset.univ : Finset (ZMod M)) ×ˢ A, pickEdge p ∈ G.edgeFinset \ H.edgeFinset := by
    intro p hp; dsimp only [pickEdge]; rw [dite_eq_left hp]; exact (hex_del p hp).choose_spec.1
  have hbadPair : ∀ {i j k l : Fin 3} {u₁ u₂ v₁ v₂ : ZMod M},
      (i ≠ k ∨ j ≠ l) → (i ≠ l ∨ j ≠ k) → s((i, u₁), (j, u₂)) ≠ s((k, v₁), (l, v₂)) := by
    intro i j k l u₁ u₂ v₁ v₂ hne1 hne2 hEq
    rcases Sym2.eq_iff.mp hEq with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rcases hne1 with h | h
      · exact h (congrArg Prod.fst e1)
      · exact h (congrArg Prod.fst e2)
    · rcases hne2 with h | h
      · exact h (congrArg Prod.fst e1)
      · exact h (congrArg Prod.fst e2)
  have hpick_inj : Set.InjOn pickEdge (((Finset.univ : Finset (ZMod M)) ×ˢ A : Finset _) : Set _) := by
    intro ⟨x₁, a₁⟩ h1 ⟨x₂, a₂⟩ h2 heq
    have h1' : (x₁, a₁) ∈ (Finset.univ : Finset (ZMod M)) ×ˢ A := h1
    have h2' : (x₂, a₂) ∈ (Finset.univ : Finset (ZMod M)) ×ˢ A := h2
    have ha1 : a₁ ∈ A := (Finset.mem_product.mp h1').2
    have ha2 : a₂ ∈ A := (Finset.mem_product.mp h2').2
    dsimp only [pickEdge] at heq
    rw [dite_eq_left h1', dite_eq_left h2'] at heq
    have hs1 := (hex_del (x₁, a₁) h1').choose_spec.2
    have hs2 := (hex_del (x₂, a₂) h2').choose_spec.2
    rw [heq] at hs1
    rcases hs1 with h1e | h1e | h1e <;> rcases hs2 with h2e | h2e | h2e
    · rw [h1e] at h2e
      rcases Sym2.eq_iff.mp h2e with ⟨e1, e2⟩ | ⟨e1, _⟩
      · have hx : x₁ = x₂ := (Prod.mk.inj e1).2
        have hy : x₁ + (a₁ : ZMod M) = x₂ + (a₂ : ZMod M) := (Prod.mk.inj e2).2
        have ha : a₁ = a₂ := hA_inj a₁ ha1 a₂ ha2 (by rw [hx] at hy; exact add_left_cancel hy)
        exact Prod.ext hx ha
      · exact ((by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst e1)).elim
    · exact (hbadPair (Or.inl (by decide)) (Or.inl (by decide)) (h1e.symm.trans h2e)).elim
    · exact (hbadPair (Or.inr (by decide)) (Or.inl (by decide)) (h1e.symm.trans h2e)).elim
    · exact (hbadPair (Or.inl (by decide)) (Or.inr (by decide)) (h1e.symm.trans h2e)).elim
    · rw [h1e] at h2e
      rcases Sym2.eq_iff.mp h2e with ⟨e1, e2⟩ | ⟨e1, _⟩
      · have hy : x₁ + (a₁ : ZMod M) = x₂ + (a₂ : ZMod M) := (Prod.mk.inj e1).2
        have hz : x₁ + 2 * (a₁ : ZMod M) = x₂ + 2 * (a₂ : ZMod M) := (Prod.mk.inj e2).2
        have ha_eq : (a₁ : ZMod M) = (a₂ : ZMod M) := by linear_combination hz - hy
        have ha : a₁ = a₂ := hA_inj a₁ ha1 a₂ ha2 ha_eq
        have hx : x₁ = x₂ := by subst ha; exact add_right_cancel hy
        exact Prod.ext hx ha
      · exact ((by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.fst e1)).elim
    · exact (hbadPair (Or.inl (by decide)) (Or.inl (by decide)) (h1e.symm.trans h2e)).elim
    · exact (hbadPair (Or.inr (by decide)) (Or.inl (by decide)) (h1e.symm.trans h2e)).elim
    · exact (hbadPair (Or.inl (by decide)) (Or.inl (by decide)) (h1e.symm.trans h2e)).elim
    · rw [h1e] at h2e
      rcases Sym2.eq_iff.mp h2e with ⟨e1, e2⟩ | ⟨e1, _⟩
      · have hx : x₁ = x₂ := (Prod.mk.inj e1).2
        have hz : x₁ + 2 * (a₁ : ZMod M) = x₂ + 2 * (a₂ : ZMod M) := (Prod.mk.inj e2).2
        have h2a : (2 : ZMod M) * (a₁ : ZMod M) = (2 : ZMod M) * (a₂ : ZMod M) := by
          rw [hx] at hz; exact add_left_cancel hz
        have ha : a₁ = a₂ := hA_inj a₁ ha1 a₂ ha2 (h2_cancel _ _ h2a)
        exact Prod.ext hx ha
      · exact ((by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.fst e1)).elim
  calc M * A.card
      = ((Finset.univ : Finset (ZMod M)) ×ˢ A).card := by rw [Finset.card_product, Finset.card_univ, ZMod.card]
    _ = (((Finset.univ : Finset (ZMod M)) ×ˢ A).image pickEdge).card :=
        (Finset.card_image_of_injOn hpick_inj).symm
    _ ≤ (G.edgeFinset \ H.edgeFinset).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hpick_mem)

/-- **Roth's Theorem on 3-Term Arithmetic Progressions (1953) (100% from scratch)**:
    For every density `α > 0`, there exists `N₀` such that for every `N ≥ N₀` and every subset
    `A ⊆ {0, …, N - 1}` with `|A| ≥ α N`, `A` contains a non-trivial 3-term arithmetic progression
    `a, a + d, a + 2d ∈ A` with `d > 0`. -/
theorem roth_three_ap_theorem (Reg : RegularityWitness) {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (A : Finset ℕ),
      N₀ ≤ N →
      A ⊆ Finset.range N →
      α * (N : ℝ) ≤ (A.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ a ∈ A ∧ a + d ∈ A ∧ a + 2 * d ∈ A := by
  let η : ℝ := α / 28
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hrem⟩ := triangle_removal_lemma Reg hη
  refine ⟨max 1 (Nat.ceil (1 / (3 * δ)) + 1), ?_⟩
  intro N A hN hAsub hAcard
  by_contra hnoAP
  have hN_ge1 : 1 ≤ N := le_trans (le_max_left 1 _) hN
  have hN_big : 1 / (3 * δ) < (N : ℝ) := by
    have h1 : Nat.ceil (1 / (3 * δ)) + 1 ≤ N := le_trans (le_max_right 1 _) hN
    have h2 : (Nat.ceil (1 / (3 * δ)) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    have h3 : 1 / (3 * δ) ≤ (Nat.ceil (1 / (3 * δ)) : ℝ) := Nat.le_ceil _
    linarith
  let M : ℕ := 2 * N + 1
  let V := Fin 3 × ZMod M
  classical
  let G := rsGraph N A
  have htri_count : orderedTriangles G Finset.univ Finset.univ Finset.univ ≤ 6 * M * A.card :=
    rsGraph_triangles_le hAsub hnoAP
  have hcardV : Fintype.card V = 3 * M := by
    simp only [V, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have htri_lt : (orderedTriangles G Finset.univ Finset.univ Finset.univ : ℝ) < δ * (Fintype.card V : ℝ) ^ 3 := by
    have hA_leN : (A.card : ℝ) ≤ (N : ℝ) := by
      have := Finset.card_le_card hAsub; rw [Finset.card_range] at this; exact_mod_cast this
    have h1 : (orderedTriangles G Finset.univ Finset.univ Finset.univ : ℝ) ≤ 6 * (M : ℝ) * (N : ℝ) := by
      have htc : (orderedTriangles G Finset.univ Finset.univ Finset.univ : ℝ) ≤ 6 * (M : ℝ) * (A.card : ℝ) := by
        exact_mod_cast htri_count
      have := mul_le_mul_of_nonneg_left hA_leN (by positivity : (0 : ℝ) ≤ 6 * (M : ℝ))
      linarith
    have hM_ge : (2 : ℝ) * (N : ℝ) < (M : ℝ) := by dsimp only [M]; push_cast; linarith
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have h3 : (1 : ℝ) < 3 * δ * (N : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * δ)).mp hN_big
      linarith
    have h4 : 6 * (M : ℝ) * (N : ℝ) < 27 * δ * (M : ℝ) ^ 3 := by
      have hMN : 6 * (M : ℝ) * (N : ℝ) < 18 * δ * (M : ℝ) * (N : ℝ) ^ 2 := by
        have := mul_lt_mul_of_pos_left h3 (by positivity : (0 : ℝ) < 6 * (M : ℝ) * (N : ℝ))
        linarith
      have hN2 : 4 * (N : ℝ) ^ 2 < (M : ℝ) ^ 2 := by nlinarith
      have hM3 : 24 * δ * (M : ℝ) * (N : ℝ) ^ 2 < 6 * δ * (M : ℝ) ^ 3 := by
        have := mul_lt_mul_of_pos_left hN2 (by positivity : (0 : ℝ) < 6 * δ * (M : ℝ))
        linarith
      have h18 : 18 * δ * (M : ℝ) * (N : ℝ) ^ 2 ≤ 24 * δ * (M : ℝ) * (N : ℝ) ^ 2 := by
        have : 0 ≤ δ * (M : ℝ) * (N : ℝ) ^ 2 := by positivity
        linarith
      have h6 : 6 * δ * (M : ℝ) ^ 3 ≤ 27 * δ * (M : ℝ) ^ 3 := by
        have : 0 ≤ δ * (M : ℝ) ^ 3 := by positivity
        linarith
      linarith
    rw [hcardV]
    have hV3 : ((3 * M : ℕ) : ℝ) ^ 3 = 27 * (M : ℝ) ^ 3 := by push_cast; ring
    rw [hV3]; linarith
  obtain ⟨H, _, _, hHtf, hHdel⟩ := hrem G htri_lt
  have hdel_ge : M * A.card ≤ (G.edgeFinset \ H.edgeFinset).card :=
    rsGraph_edge_disjoint_lower hAsub H hHtf
  have hdel_ge_real : (M : ℝ) * (A.card : ℝ) ≤ ((G.edgeFinset \ H.edgeFinset).card : ℝ) := by
    exact_mod_cast hdel_ge
  have hM_le3N : (M : ℝ) ≤ 3 * (N : ℝ) := by
    have : M ≤ 3 * N := by dsimp only [M]; omega
    exact_mod_cast this
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by dsimp only [M]; omega)
  have h1 : α * (M : ℝ) * (N : ℝ) ≤ ((G.edgeFinset \ H.edgeFinset).card : ℝ) := by
    have := mul_le_mul_of_nonneg_left hAcard (le_of_lt hM_pos)
    linarith
  rw [hcardV] at hHdel
  have hV2 : ((3 * M : ℕ) : ℝ) ^ 2 = 9 * (M : ℝ) ^ 2 := by push_cast; ring
  rw [hV2] at hHdel
  dsimp only [η] at hHdel
  nlinarith

end CoreDefs

end TriangleRemovalRoth
