import Mathlib
namespace ECDLP
namespace R964
open scoped BigOperators
structure S4Hypergraph (VF VL S : Type*) where
  f : S → VF
  l1 : S → VL
  l2 : S → VL
noncomputable def ColsCancel {K VF VL S : Type*} [Field K] [Fintype S]
    [Fintype VF] [Fintype VL] (G : S4Hypergraph VF VL S)
    (sf sl1 sl2 c : S → K) : Prop := by
  classical
  exact
    (∀ i : VF, ∑ t : S, (if G.f t = i then c t * sf t else 0) = 0) ∧
    (∀ j : VL, ∑ t : S,
      ((if G.l1 t = j then c t * sl1 t else 0) +
       (if G.l2 t = j then c t * sl2 t else 0)) = 0)
def Relation {K VF VL S : Type*} [CommRing K] (G : S4Hypergraph VF VL S)
    (sf sl1 sl2 u v : S → K) (F : VF → K) (L : VL → K) (n : K) : Prop :=
  ∀ t : S,
    u t + v t * n =
      sf t * F (G.f t) + sl1 t * L (G.l1 t) + sl2 t * L (G.l2 t)
lemma sum_col {K VF S : Type*} [CommRing K] [Fintype S] [Fintype VF]
    [DecidableEq VF] (f : S → VF) (a : S → K) (F : VF → K) :
    (∑ i : VF, (∑ t : S, if f t = i then a t else 0) * F i)
      = ∑ t : S, a t * F (f t) := by
  classical
  calc
    ∑ i : VF, (∑ t : S, if f t = i then a t else 0) * F i
        = ∑ i : VF, ∑ t : S, (if f t = i then a t else 0) * F i := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_mul]
    _ = ∑ t : S, ∑ i : VF, (if f t = i then a t else 0) * F i := by
            rw [Finset.sum_comm]
    _ = ∑ t : S, a t * F (f t) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [Finset.sum_eq_single (f t)]
            · simp
            · intro b _ hb
              have hne : f t ≠ b := fun h => hb h.symm
              simp [hne]
            · intro h
              exact absurd (Finset.mem_univ (f t)) h
variable {K VF VL S : Type*} [Field K] [Fintype VF] [Fintype VL] [Fintype S]
theorem cancellation_identity
    (G : S4Hypergraph VF VL S)
    (sf sl1 sl2 u v : S → K) (F : VF → K) (L : VL → K) (n : K)
    (hrel : Relation G sf sl1 sl2 u v F L n)
    (c : S → K) (hc : ColsCancel G sf sl1 sl2 c) :
    (∑ t : S, c t * v t) * n = -(∑ t : S, c t * u t) := by
  classical
  have hLHS : ∑ t : S, c t * (u t + v t * n) =
      (∑ t : S, c t * u t) + (∑ t : S, c t * v t) * n := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  have hF : ∑ t : S, (c t * sf t) * F (G.f t) = 0 := by
    rw [← sum_col (fun t => G.f t) (fun t => c t * sf t) F]
    apply Finset.sum_eq_zero
    intro i _
    rw [hc.1 i, zero_mul]
  have hL : (∑ t : S, (c t * sl1 t) * L (G.l1 t)) +
      (∑ t : S, (c t * sl2 t) * L (G.l2 t)) = 0 := by
    rw [← sum_col (fun t => G.l1 t) (fun t => c t * sl1 t) L,
      ← sum_col (fun t => G.l2 t) (fun t => c t * sl2 t) L,
      ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    rw [← add_mul, ← Finset.sum_add_distrib, hc.2 j, zero_mul]
  have hRHS : ∑ t : S, c t *
      (sf t * F (G.f t) + sl1 t * L (G.l1 t) + sl2 t * L (G.l2 t)) = 0 := by
    have hsplit : ∑ t : S, c t *
        (sf t * F (G.f t) + sl1 t * L (G.l1 t) + sl2 t * L (G.l2 t)) =
        (∑ t, (c t * sf t) * F (G.f t)) +
        (∑ t, (c t * sl1 t) * L (G.l1 t)) +
        (∑ t, (c t * sl2 t) * L (G.l2 t)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]
    rw [hsplit, hF, zero_add, hL]
  have hzero : (∑ t : S, c t * u t) + (∑ t : S, c t * v t) * n = 0 := by
    rw [← hLHS, ← hRHS]
    exact Finset.sum_congr rfl fun t _ => by rw [hrel t]
  rw [add_comm] at hzero
  exact eq_neg_of_add_eq_zero_left hzero
theorem dependency_recovery
    (G : S4Hypergraph VF VL S)
    (sf sl1 sl2 u v : S → K) (F : VF → K) (L : VL → K) (n : K)
    (hrel : Relation G sf sl1 sl2 u v F L n)
    (c : S → K) (hc : ColsCancel G sf sl1 sl2 c)
    (hden : (∑ t : S, c t * v t) ≠ 0) :
    n = -(∑ t : S, c t * u t) / (∑ t : S, c t * v t) := by
  classical
  have h := cancellation_identity G sf sl1 sl2 u v F L n hrel c hc
  rw [eq_div_iff hden, mul_comm]
  exact h
noncomputable def supp (c : S → K) : Finset S := by
  classical
  exact Finset.univ.filter (fun t => c t ≠ 0)
noncomputable def usedF (G : S4Hypergraph VF VL S) (c : S → K) : Finset VF := by
  classical
  exact Finset.univ.filter (fun i => ∃ t : S, c t ≠ 0 ∧ G.f t = i)
noncomputable def usedL (G : S4Hypergraph VF VL S) (c : S → K) : Finset VL := by
  classical
  exact Finset.univ.filter
    (fun j => ∃ t : S, c t ≠ 0 ∧ (G.l1 t = j ∨ G.l2 t = j))
noncomputable def degF (G : S4Hypergraph VF VL S) (c : S → K) (i : VF) : ℕ := by
  classical
  exact ((supp c).filter (fun t => G.f t = i)).card
noncomputable def degL (G : S4Hypergraph VF VL S) (c : S → K) (j : VL) := by
  classical
  exact ((supp c).filter (fun t => G.l1 t = j ∨ G.l2 t = j)).card
theorem usedF_degree_ge_two
    (G : S4Hypergraph VF VL S) (sf sl1 sl2 c : S → K)
    (hsf : ∀ t, sf t ≠ 0) (hc : ColsCancel G sf sl1 sl2 c)
    {i : VF} (hi : i ∈ usedF G c) :
    2 ≤ degF G c i := by
  classical
  simp only [usedF, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨t0, hct0, hft0⟩ := hi
  have ht0supp : t0 ∈ supp c := by simp [supp, hct0]
  have hpos : 0 < degF G c i := by
    rw [degF]
    exact Finset.card_pos.mpr ⟨t0, by simp [ht0supp, hft0]⟩
  by_contra hnot
  have hlt : degF G c i < 2 := by omega
  have hcard1 : degF G c i = 1 := by omega
  set F : Finset S := (supp c).filter (fun t => G.f t = i) with hFdef
  have hFcard : F.card = 1 := by
    rw [hFdef]
    have h := hcard1
    rw [degF] at h
    exact h
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hFcard
  have hsum : ∑ t : S, (if G.f t = i then c t * sf t else 0) = c t0 * sf t0 := by
    rw [Finset.sum_eq_single t0]
    · simp [hft0]
    · intro t _ htne
      by_cases hfi : G.f t = i
      · by_cases hct : c t = 0
        · simp [hct]
        · have htF : t ∈ F := by
            simp only [hFdef, Finset.mem_filter, supp, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨hct, hfi⟩
          have htu : t = u := by rw [hu] at htF; simpa using htF
          have ht0F : t0 ∈ F := by
            simp only [hFdef, Finset.mem_filter, supp, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨hct0, hft0⟩
          have ht0u : t0 = u := by rw [hu] at ht0F; simpa using ht0F
          exact absurd (htu.trans ht0u.symm) htne
      · simp [hfi]
    · intro h
      exact absurd (Finset.mem_univ t0) h
  have hzero := hc.1 i
  rw [hsum] at hzero
  exact (mul_ne_zero hct0 (hsf t0)) hzero
theorem usedL_degree_ge_two
    (G : S4Hypergraph VF VL S) (sf sl1 sl2 c : S → K)
    (hsl1 : ∀ t, sl1 t ≠ 0) (hsl2 : ∀ t, sl2 t ≠ 0)
    (hdist : ∀ t, G.l1 t ≠ G.l2 t) (hc : ColsCancel G sf sl1 sl2 c)
    {j : VL} (hj : j ∈ usedL G c) :
    2 ≤ degL G c j := by
  classical
  simp only [usedL, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨t0, hct0, hinc0⟩ := hj
  have ht0supp : t0 ∈ supp c := by simp [supp, hct0]
  have hpos : 0 < degL G c j := by
    rw [degL]
    exact Finset.card_pos.mpr ⟨t0, by simp [ht0supp, hinc0]⟩
  by_contra hnot
  have hlt : degL G c j < 2 := by omega
  have hcard1 : degL G c j = 1 := by omega
  set F : Finset S := (supp c).filter (fun t => G.l1 t = j ∨ G.l2 t = j) with hFdef
  have hFcard : F.card = 1 := by
    rw [hFdef]
    have h := hcard1
    rw [degL] at h
    exact h
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hFcard
  have hsum : ∑ t : S,
      ((if G.l1 t = j then c t * sl1 t else 0) +
       (if G.l2 t = j then c t * sl2 t else 0)) =
      ((if G.l1 t0 = j then c t0 * sl1 t0 else 0) +
       (if G.l2 t0 = j then c t0 * sl2 t0 else 0)) := by
    rw [Finset.sum_eq_single t0]
    · intro t _ htne
      by_cases hct : c t = 0
      · simp [hct]
      · by_cases hinc : G.l1 t = j ∨ G.l2 t = j
        · have htF : t ∈ F := by
            simp only [hFdef, Finset.mem_filter, supp, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨hct, hinc⟩
          have htu : t = u := by rw [hu] at htF; simpa using htF
          have ht0F : t0 ∈ F := by
            simp only [hFdef, Finset.mem_filter, supp, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨hct0, hinc0⟩
          have ht0u : t0 = u := by rw [hu] at ht0F; simpa using ht0F
          exact absurd (htu.trans ht0u.symm) htne
        · have h1 : G.l1 t ≠ j := fun h => hinc (Or.inl h)
          have h2 : G.l2 t ≠ j := fun h => hinc (Or.inr h)
          simp [h1, h2]
    · intro h
      exact absurd (Finset.mem_univ t0) h
  have hterm_ne :
      ((if G.l1 t0 = j then c t0 * sl1 t0 else 0) +
       (if G.l2 t0 = j then c t0 * sl2 t0 else 0)) ≠ 0 := by
    have hne12 : G.l1 t0 ≠ G.l2 t0 := hdist t0
    rcases hinc0 with h1 | h2
    · have h2' : G.l2 t0 ≠ j := by
        intro h; exact hne12 (h1.trans h.symm)
      simp [h1, h2', mul_ne_zero hct0 (hsl1 t0)]
    · have h1' : G.l1 t0 ≠ j := by
        intro h; exact hne12 (h.trans h2.symm)
      simp [h1', h2, mul_ne_zero hct0 (hsl2 t0)]
  have hzero := hc.2 j
  rw [hsum] at hzero
  exact hterm_ne hzero
theorem sum_degF
    (G : S4Hypergraph VF VL S) (c : S → K) :
    ∑ i ∈ usedF G c, degF G c i = (supp c).card := by
  classical
  calc
    ∑ i ∈ usedF G c, degF G c i
        = ∑ i ∈ usedF G c, ∑ t ∈ supp c,
            (if G.f t = i then (1 : ℕ) else 0) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [degF]
            exact Finset.card_filter (fun t => G.f t = i) (supp c)
    _ = ∑ t ∈ supp c, ∑ i ∈ usedF G c,
            (if G.f t = i then (1 : ℕ) else 0) := by
            rw [Finset.sum_comm]
    _ = ∑ t ∈ supp c, (1 : ℕ) := by
            apply Finset.sum_congr rfl
            intro t ht
            have hct : c t ≠ 0 := by
              have ht' : t ∈ supp c := ht
              simpa [supp] using ht'
            have hmem : G.f t ∈ usedF G c := by
              simp only [usedF, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨t, hct, rfl⟩
            rw [Finset.sum_eq_single (G.f t)]
            · simp
            · intro b _ hb
              have hne : G.f t ≠ b := fun h => hb h.symm
              simp [hne]
            · intro h
              exact absurd hmem h
    _ = (supp c).card := by simp
theorem sum_degL
    (G : S4Hypergraph VF VL S) (c : S → K)
    (hdist : ∀ t, G.l1 t ≠ G.l2 t) :
    ∑ j ∈ usedL G c, degL G c j = 2 * (supp c).card := by
  classical
  calc
    ∑ j ∈ usedL G c, degL G c j
        = ∑ j ∈ usedL G c, ∑ t ∈ supp c,
            (if G.l1 t = j ∨ G.l2 t = j then (1 : ℕ) else 0) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [degL]
            exact Finset.card_filter (fun t => G.l1 t = j ∨ G.l2 t = j) (supp c)
    _ = ∑ t ∈ supp c, ∑ j ∈ usedL G c,
            (if G.l1 t = j ∨ G.l2 t = j then (1 : ℕ) else 0) := by
            rw [Finset.sum_comm]
    _ = ∑ t ∈ supp c, (2 : ℕ) := by
            apply Finset.sum_congr rfl
            intro t ht
            have hct : c t ≠ 0 := by
              have ht' : t ∈ supp c := ht
              simpa [supp] using ht'
            have h1mem : G.l1 t ∈ usedL G c := by
              simp only [usedL, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨t, hct, Or.inl rfl⟩
            have h2mem : G.l2 t ∈ usedL G c := by
              simp only [usedL, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨t, hct, Or.inr rfl⟩
            have hsplit : ∀ j,
                (if G.l1 t = j ∨ G.l2 t = j then (1 : ℕ) else 0) =
                (if G.l1 t = j then (1 : ℕ) else 0) +
                (if G.l2 t = j then (1 : ℕ) else 0) := by
              intro j
              by_cases h1 : G.l1 t = j
              · have h2 : G.l2 t ≠ j := by
                  intro h; exact hdist t (h1.trans h.symm)
                simp [h1, h2]
              · by_cases h2 : G.l2 t = j <;> simp [h1, h2]
            rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib]
            have hs1 : ∑ j ∈ usedL G c,
                (if G.l1 t = j then (1 : ℕ) else 0) = 1 := by
              rw [Finset.sum_eq_single (G.l1 t)]
              · simp
              · intro b _ hb; have hne : G.l1 t ≠ b := fun h => hb h.symm; simp [hne]
              · intro h; exact absurd h1mem h
            have hs2 : ∑ j ∈ usedL G c,
                (if G.l2 t = j then (1 : ℕ) else 0) = 1 := by
              rw [Finset.sum_eq_single (G.l2 t)]
              · simp
              · intro b _ hb; have hne : G.l2 t ≠ b := fun h => hb h.symm; simp [hne]
              · intro h; exact absurd h2mem h
            rw [hs1, hs2]
    _ = 2 * (supp c).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
theorem counting_VF_bound
    (G : S4Hypergraph VF VL S) (sf sl1 sl2 c : S → K)
    (hsf : ∀ t, sf t ≠ 0) (hc : ColsCancel G sf sl1 sl2 c) :
    2 * (usedF G c).card ≤ Fintype.card S := by
  classical
  have hdeg : ∀ i ∈ usedF G c, 2 ≤ degF G c i :=
    fun i hi => usedF_degree_ge_two G sf sl1 sl2 c hsf hc hi
  have hsumle : ∑ i ∈ usedF G c, (2 : ℕ) ≤ ∑ i ∈ usedF G c, degF G c i :=
    Finset.sum_le_sum hdeg
  have hleft : ∑ i ∈ usedF G c, (2 : ℕ) = 2 * (usedF G c).card := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hleft, sum_degF G c] at hsumle
  exact le_trans hsumle (Finset.card_le_univ (supp c))
theorem counting_VL_bound
    (G : S4Hypergraph VF VL S) (sf sl1 sl2 c : S → K)
    (hsl1 : ∀ t, sl1 t ≠ 0) (hsl2 : ∀ t, sl2 t ≠ 0)
    (hdist : ∀ t, G.l1 t ≠ G.l2 t) (hc : ColsCancel G sf sl1 sl2 c) :
    (usedL G c).card ≤ Fintype.card S := by
  classical
  have hdeg : ∀ j ∈ usedL G c, 2 ≤ degL G c j :=
    fun j hj => usedL_degree_ge_two G sf sl1 sl2 c hsl1 hsl2 hdist hc hj
  have hsumle : ∑ j ∈ usedL G c, (2 : ℕ) ≤ ∑ j ∈ usedL G c, degL G c j :=
    Finset.sum_le_sum hdeg
  have hleft : ∑ j ∈ usedL G c, (2 : ℕ) = 2 * (usedL G c).card := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hleft, sum_degL G c hdist] at hsumle
  have hcard : (usedL G c).card ≤ (supp c).card := by omega
  exact le_trans hcard (Finset.card_le_univ (supp c))
theorem counting_total_bound
    (G : S4Hypergraph VF VL S) (sf sl1 sl2 c : S → K)
    (hsf : ∀ t, sf t ≠ 0) (hsl1 : ∀ t, sl1 t ≠ 0) (hsl2 : ∀ t, sl2 t ≠ 0)
    (hdist : ∀ t, G.l1 t ≠ G.l2 t) (hc : ColsCancel G sf sl1 sl2 c) :
    2 * ((usedF G c).card + (usedL G c).card) ≤ 3 * Fintype.card S := by
  classical
  have hF : 2 * (usedF G c).card ≤ Fintype.card S :=
    counting_VF_bound G sf sl1 sl2 c hsf hc
  have hL : (usedL G c).card ≤ Fintype.card S :=
    counting_VL_bound G sf sl1 sl2 c hsl1 hsl2 hdist hc
  omega
end R964
end ECDLP
