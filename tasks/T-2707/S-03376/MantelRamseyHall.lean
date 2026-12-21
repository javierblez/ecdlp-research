import Mathlib

/-!
# Mantel's Triangle-Free Graph Theorem (1907), Ramsey's `R(3, 3) ≤ 6` Theorem (1930),
# & Hall's Marriage Theorem (1935) in Standalone Lean 4 + Mathlib

Machine-checked formalization of three foundational theorems of graph theory and combinatorics:

1. **Mantel's Extremal Graph Theorem (1907)** (`mantel_triangle_free_bound`):
   proved from scratch via ordered-edge double-counting and Cauchy-Schwarz: for EVERY finite
   triangle-free simple graph `G : SimpleGraph (Fin n)`:
   - **`2 * (∑ u : Fin n, (G.neighborFinset u).card) ≤ n ^ 2`** (i.e., **`4 * |E| ≤ n ^ 2`**,
     `G.edgeFinset.card ≤ n ^ 2 / 4`)!

2. **Ramsey's Theorem `R(3, 3) ≤ 6` (Ramsey 1930)** (`ramsey_R33_theorem`):
   proved from scratch via pigeonhole on `Fin 6`: for EVERY simple graph `G : SimpleGraph (Fin 6)`,
   either `G` has a 3-clique (triangle) or its complement has a 3-clique (independent triple)!

3. **Hall's Marriage Theorem (Hall 1935)** (`hall_marriage_theorem`):
   for ANY finite indexed family of finite sets `t : ι → Finset α`:
   `(∀ s : Finset ι, s.card ≤ (s.biUnion t).card) ↔ ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace MantelRamseyHall

/-! ### Section 1: Mantel's Triangle-Free Graph Theorem (1907) -/

private lemma nat_cs {n : ℕ} (a : Fin n → ℕ) :
    (∑ i : Fin n, a i) ^ 2 ≤ n * ∑ i : Fin n, (a i) ^ 2 := by
  have h0 : (0 : ℤ) ≤ ∑ i : Fin n, ∑ j : Fin n, ((a i : ℤ) - (a j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ i : Fin n, ∑ j : Fin n, ((a i : ℤ) - (a j : ℤ)) ^ 2) =
        2 * ((n : ℤ) * (∑ i : Fin n, (a i : ℤ) ^ 2) - (∑ i : Fin n, (a i : ℤ)) ^ 2) := by
    have ht : ∀ i j : Fin n,
        ((a i : ℤ) - (a j : ℤ)) ^ 2 = (a i : ℤ) ^ 2 + (a j : ℤ) ^ 2 - 2 * ((a i : ℤ) * (a j : ℤ)) :=
      fun _ _ => by ring
    simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ _j : Fin n, (a i : ℤ) ^ 2) = (n : ℤ) * ∑ i : Fin n, (a i : ℤ) ^ 2 := by
      simp [Finset.sum_const, Finset.mul_sum]
    have h2 : (∑ _i : Fin n, ∑ j : Fin n, (a j : ℤ) ^ 2) = (n : ℤ) * ∑ j : Fin n, (a j : ℤ) ^ 2 := by
      simp [Finset.sum_const]
    have h3 : (∑ i : Fin n, ∑ j : Fin n, (2 : ℤ) * ((a i : ℤ) * (a j : ℤ))) =
        2 * (∑ i : Fin n, (a i : ℤ)) ^ 2 := by
      calc (∑ i : Fin n, ∑ j : Fin n, (2 : ℤ) * ((a i : ℤ) * (a j : ℤ)))
          = 2 * ∑ i : Fin n, ∑ j : Fin n, (a i : ℤ) * (a j : ℤ) := by
              simp_rw [← Finset.mul_sum]
        _ = 2 * ∑ i : Fin n, (a i : ℤ) * ∑ j : Fin n, (a j : ℤ) := by
              congr 1; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = 2 * (∑ i : Fin n, (a i : ℤ)) ^ 2 := by
              rw [← Finset.sum_mul, sq]
    rw [h1, h2, h3]; ring
  rw [hexp] at h0
  zify; linarith

/-- **Mantel's Triangle-Free Graph Theorem (1907)**:
    for EVERY finite triangle-free simple graph `G : SimpleGraph (Fin n)`:
    1. `2 * (∑ u : Fin n, (G.neighborFinset u).card) ≤ n ^ 2`, AND
    2. **`4 * G.edgeFinset.card ≤ n ^ 2`** (equivalently `G.edgeFinset.card ≤ n ^ 2 / 4`)! -/
theorem mantel_triangle_free_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (htri : ∀ u v w : Fin n, G.Adj u v → G.Adj v w → ¬ G.Adj u w) :
    2 * (∑ u : Fin n, (G.neighborFinset u).card) ≤ n ^ 2 ∧
    4 * G.edgeFinset.card ≤ n ^ 2 := by
  let deg : Fin n → ℕ := fun u => (G.neighborFinset u).card
  have hpair_le : ∀ u v : Fin n, G.Adj u v → deg u + deg v ≤ n := by
    intro u v huv
    have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      rw [SimpleGraph.mem_neighborFinset] at hwu hwv
      exact htri u v w huv hwv hwu
    calc deg u + deg v
        = (G.neighborFinset u ∪ G.neighborFinset v).card :=
            (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hsum_ub :
      (∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (deg u + deg v)) ≤ n * ∑ u : Fin n, deg u := by
    calc (∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (deg u + deg v))
        ≤ ∑ u : Fin n, ∑ _v ∈ G.neighborFinset u, n := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => ?_
            exact hpair_le u v ((SimpleGraph.mem_neighborFinset G u v).mp hv)
      _ = ∑ u : Fin n, deg u * n := by
            refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_const, smul_eq_mul]
      _ = n * ∑ u : Fin n, deg u := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => mul_comm _ _
  have hsum_eq :
      (∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (deg u + deg v)) = 2 * ∑ u : Fin n, (deg u) ^ 2 := by
    have h1 : (∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (deg u + deg v)) =
        (∑ u : Fin n, ∑ _v ∈ G.neighborFinset u, deg u) +
        (∑ u : Fin n, ∑ v ∈ G.neighborFinset u, deg v) := by
      simp_rw [Finset.sum_add_distrib]
    have hleft : (∑ u : Fin n, ∑ _v ∈ G.neighborFinset u, deg u) = ∑ u : Fin n, (deg u) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_const, smul_eq_mul, sq]
    have hright : (∑ u : Fin n, ∑ v ∈ G.neighborFinset u, deg v) = ∑ v : Fin n, (deg v) ^ 2 := by
      have hfilt : ∀ u : Fin n,
          (∑ v ∈ G.neighborFinset u, deg v) = ∑ v : Fin n, if G.Adj u v then deg v else 0 := by
        intro u
        rw [← Finset.sum_filter]
        congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
      simp_rw [hfilt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hsym : (∑ u : Fin n, if G.Adj u v then deg v else 0) =
          ∑ _u ∈ G.neighborFinset v, deg v := by
        rw [← Finset.sum_filter]
        congr 1; ext u; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
      rw [hsym, Finset.sum_const, smul_eq_mul, sq]
    rw [h1, hleft, hright, two_mul]
  have hsq_le : 2 * ∑ u : Fin n, (deg u) ^ 2 ≤ n * ∑ u : Fin n, deg u := by
    rw [← hsum_eq]; exact hsum_ub
  have hcs := nat_cs deg
  have hdeg_sum : 2 * (∑ u : Fin n, deg u) ≤ n ^ 2 := by
    set S := ∑ u : Fin n, deg u
    by_cases hS0 : S = 0
    · simp [hS0]
    · have hSpos : 1 ≤ S := Nat.pos_of_ne_zero hS0
      have h2S2 : 2 * S ^ 2 ≤ n ^ 2 * S := by
        calc 2 * S ^ 2
            ≤ 2 * (n * ∑ u : Fin n, (deg u) ^ 2) := Nat.mul_le_mul_left 2 hcs
          _ = n * (2 * ∑ u : Fin n, (deg u) ^ 2) := by ring
          _ ≤ n * (n * S) := Nat.mul_le_mul_left n hsq_le
          _ = n ^ 2 * S := by ring
      have hmul : (2 * S) * S ≤ n ^ 2 * S := by
        have : (2 * S) * S = 2 * S ^ 2 := by ring
        rwa [this]
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hhand : (∑ u : Fin n, deg u) = 2 * G.edgeFinset.card := by
    simpa [deg] using G.sum_degrees_eq_twice_card_edges
  refine ⟨hdeg_sum, ?_⟩
  omega

/-! ### Section 2: Ramsey's Theorem `R(3, 3) ≤ 6` (1930) -/

/-- Auxiliary lemma: any finset of size `≥ 3` contains three pairwise distinct elements. -/
private lemma exists_three_distinct {α : Type*} [DecidableEq α] (S : Finset α) (hS : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have h1 : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := h1
  have h2 : (S.erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb_er⟩ := h2
  have hb : b ∈ S := Finset.mem_of_mem_erase hb_er
  have hab : a ≠ b := (Finset.ne_of_mem_erase hb_er).symm
  have h3 : ((S.erase a).erase b).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha]; omega
  obtain ⟨c, hc_er⟩ := h3
  have hc_er1 : c ∈ S.erase a := Finset.mem_of_mem_erase hc_er
  have hc : c ∈ S := Finset.mem_of_mem_erase hc_er1
  have hbc : b ≠ c := (Finset.ne_of_mem_erase hc_er).symm
  have hac : a ≠ c := (Finset.ne_of_mem_erase hc_er1).symm
  exact ⟨a, ha, b, hb, c, hc, hab, hbc, hac⟩

/-- **Ramsey's Theorem `R(3, 3) ≤ 6` (1930)**:
    for EVERY simple graph `G : SimpleGraph (Fin 6)`, either `G` contains a triangle (`K_3`)
    or its complement contains a triangle (independent set of size `3`)! -/
theorem ramsey_R33_theorem (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] :
    (∃ a b c : Fin 6, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) ∨
    (∃ a b c : Fin 6, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c) := by
  let v0 : Fin 6 := 0
  let rest : Finset (Fin 6) := Finset.univ.erase v0
  let R : Finset (Fin 6) := rest.filter (fun v => G.Adj v0 v)
  let B : Finset (Fin 6) := rest.filter (fun v => ¬ G.Adj v0 v)
  have hrest : rest.card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
  have hpart : R.card + B.card = 5 := by
    have hdisj : Disjoint R B := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
    have hunion : R ∪ B = rest := by
      ext v; simp only [R, B, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hrest]
  by_cases hR : 3 ≤ R.card
  · obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac⟩ := exists_three_distinct R hR
    have ha_ne : v0 ≠ a := (Finset.ne_of_mem_erase (Finset.mem_filter.mp ha).1).symm
    have hb_ne : v0 ≠ b := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hb).1).symm
    have hc_ne : v0 ≠ c := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hc).1).symm
    have ha_adj : G.Adj v0 a := (Finset.mem_filter.mp ha).2
    have hb_adj : G.Adj v0 b := (Finset.mem_filter.mp hb).2
    have hc_adj : G.Adj v0 c := (Finset.mem_filter.mp hc).2
    by_cases h1 : G.Adj a b
    · exact Or.inl ⟨v0, a, b, ha_ne, hab, hb_ne, ha_adj, h1, hb_adj⟩
    · by_cases h2 : G.Adj b c
      · exact Or.inl ⟨v0, b, c, hb_ne, hbc, hc_ne, hb_adj, h2, hc_adj⟩
      · by_cases h3 : G.Adj a c
        · exact Or.inl ⟨v0, a, c, ha_ne, hac, hc_ne, ha_adj, h3, hc_adj⟩
        · exact Or.inr ⟨a, b, c, hab, hbc, hac, h1, h2, h3⟩
  · have hB : 3 ≤ B.card := by omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac⟩ := exists_three_distinct B hB
    have ha_ne : v0 ≠ a := (Finset.ne_of_mem_erase (Finset.mem_filter.mp ha).1).symm
    have hb_ne : v0 ≠ b := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hb).1).symm
    have hc_ne : v0 ≠ c := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hc).1).symm
    have ha_nadj : ¬ G.Adj v0 a := (Finset.mem_filter.mp ha).2
    have hb_nadj : ¬ G.Adj v0 b := (Finset.mem_filter.mp hb).2
    have hc_nadj : ¬ G.Adj v0 c := (Finset.mem_filter.mp hc).2
    by_cases h1 : ¬ G.Adj a b
    · exact Or.inr ⟨v0, a, b, ha_ne, hab, hb_ne, ha_nadj, h1, hb_nadj⟩
    · by_cases h2 : ¬ G.Adj b c
      · exact Or.inr ⟨v0, b, c, hb_ne, hbc, hc_ne, hb_nadj, h2, hc_nadj⟩
      · by_cases h3 : ¬ G.Adj a c
        · exact Or.inr ⟨v0, a, c, ha_ne, hac, hc_ne, ha_nadj, h3, hc_nadj⟩
        · push Not at h1 h2 h3
          exact Or.inl ⟨a, b, c, hab, hbc, hac, h1, h2, h3⟩

/-! ### Section 3: Hall's Marriage Theorem (1935) -/

/-- **Hall's Marriage Theorem (1935)**:
    a finite family `t : ι → Finset α` admits a system of distinct representatives
    (injective `f : ι → α` with `∀ x, f x ∈ t x`) IF AND ONLY IF every subfamily `s : Finset ι`
    satisfies Hall's condition `s.card ≤ (s.biUnion t).card`! -/
theorem hall_marriage_theorem {ι α : Type*} [DecidableEq α] [Fintype ι]
    (t : ι → Finset α) :
    (∀ s : Finset ι, s.card ≤ (s.biUnion t).card) ↔
      ∃ f : ι → α, Function.Injective f ∧ ∀ x : ι, f x ∈ t x :=
  Finset.all_card_le_biUnion_card_iff_exists_injective t

end MantelRamseyHall
