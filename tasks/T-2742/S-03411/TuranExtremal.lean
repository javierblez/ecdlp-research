import Mathlib

/-!
# Turan's Extremal Graph Theorem (1941) & Exact Sharpness via the Turan Graph T(n, r)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `turan_edge_bound`: For every finite `K_{r+1}`-free simple graph `G` on `V` (`1 ≤ r`),
   `2 * r * G.edgeFinset.card ≤ (r - 1) * (Fintype.card V)^2`
   (proved via Erdos's 1970 maximum-degree neighborhood induction and exact degree-sum splitting).
2. `turanGraph_cliqueFree`: The complete `r`-partite Turan graph `T(n, r)` on `Fin n` is
   `K_{r+1}`-free (proved via Pigeonhole on residue classes mod `r`).
3. `turanGraph_exact_edges`: When `r ∣ n` (`n = r * q`), `T(r * q, r)` achieves exact equality
   `2 * r * (turanGraph (r * q) r).edgeFinset.card = (r - 1) * (r * q)^2`, proving Turan's bound
   is sharp for every `r ≥ 1` and `q ≥ 0`.
-/

namespace TuranExtremal

open Finset SimpleGraph

universe u

private lemma turan_aux (k : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.CliqueFree (k + 2) →
      2 * (k + 1) * G.edgeFinset.card ≤ k * (Fintype.card V) ^ 2 := by
  induction k with
  | zero =>
    intro V _ _ G _ hcf
    have hzero : G.edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := G.mem_edgeFinset.mp he
        have hne : a ≠ b := G.ne_of_adj hab
        have hcl : G.IsNClique 2 ({a, b} : Finset V) := by
          refine ⟨?_, Finset.card_pair hne⟩
          intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · exact hab
          · exact hab.symm
          · exact (hxy rfl).elim
        exact hcf ({a, b} : Finset V) hcl
    simp [hzero]
  | succ k ih =>
    intro V _ _ G _ hcf
    by_cases hV : IsEmpty V
    · have hzero : G.edgeFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with
        | _ a _ => exact hV.false a
      simp [hzero]
    · have : Nonempty V := not_isEmpty_iff.mp hV
      obtain ⟨v, _, hv_max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset V) (fun u => G.degree u) Finset.univ_nonempty
      let A : Finset V := G.neighborFinset v
      let B : Finset V := Aᶜ
      let d : ℕ := G.degree v
      let n : ℕ := Fintype.card V
      have hA_card : A.card = d := G.card_neighborFinset_eq_degree v
      have hAB_disj : Disjoint A B := disjoint_compl_right
      have hAB_union : A ∪ B = Finset.univ := Finset.union_compl A
      have hAB_card : d + B.card = n := by
        have h1 : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB_disj
        rw [hAB_union, Finset.card_univ, hA_card] at h1
        exact h1.symm
      let H : SimpleGraph {x : V // x ∈ (A : Set V)} := G.induce (A : Set V)
      have hH_card : Fintype.card {x : V // x ∈ (A : Set V)} = d := by
        simpa only [Finset.mem_coe, Fintype.card_coe] using hA_card
      have hH_cf : H.CliqueFree (k + 2) := by
        intro s hs
        let sV : Finset V := s.map (Function.Embedding.subtype _)
        have hv_not_sV : v ∉ sV := by
          intro hv_mem
          rcases Finset.mem_map.mp hv_mem with ⟨⟨x, hxA⟩, _, hxv⟩
          dsimp only [Function.Embedding.subtype_apply] at hxv
          rw [hxv] at hxA
          exact G.ne_of_adj ((G.mem_neighborFinset v v).mp hxA) rfl
        have ht_card : (insert v sV).card = k + 3 := by
          rw [Finset.card_insert_of_notMem hv_not_sV, Finset.card_map, hs.card_eq]
        have ht_clique : G.IsClique ((insert v sV : Finset V) : Set V) := by
          intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_insert, sV, Finset.mem_map,
            Function.Embedding.subtype_apply] at hx hy
          rcases hx with hxv | ⟨⟨x', hx'A⟩, hx's, rfl⟩
          · rcases hy with hyv | ⟨⟨y', hy'A⟩, _, rfl⟩
            · exact (hxy (hxv.trans hyv.symm)).elim
            · rw [hxv]
              exact (G.mem_neighborFinset v y').mp hy'A
          · rcases hy with hyv | ⟨⟨y', hy'A⟩, hy's, rfl⟩
            · rw [hyv]
              exact ((G.mem_neighborFinset v x').mp hx'A).symm
            · have hne_sub : (⟨x', hx'A⟩ : {z : V // z ∈ (A : Set V)}) ≠ ⟨y', hy'A⟩ := by
                intro heq; exact hxy (congrArg Subtype.val heq)
              exact hs.isClique hx's hy's hne_sub
        exact hcf (insert v sV) ⟨ht_clique, ht_card⟩
      have hH_bound : 2 * (k + 1) * H.edgeFinset.card ≤ k * d ^ 2 := by
        simpa only [hH_card] using ih H hH_cf
      -- Relate H.degree to neighbors inside A
      have h_degH_sum : ∑ u ∈ A, (G.neighborFinset u ∩ A).card = 2 * H.edgeFinset.card := by
        rw [← H.sum_degrees_eq_twice_card_edges]
        rw [← Finset.sum_coe_sort A (fun u => (G.neighborFinset u ∩ A).card)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← H.card_neighborFinset_eq_degree x]
        refine Finset.card_bij (fun y _ => (⟨y, (Finset.mem_inter.mp ‹_›).2⟩ : {z : V // z ∈ (A : Set V)}))
          ?_ ?_ ?_
        · intro y hy
          rw [Finset.mem_inter] at hy
          rw [H.mem_neighborFinset]
          exact (G.mem_neighborFinset x.1 y).mp hy.1
        · intro y1 _ y2 _ h
          exact congrArg Subtype.val h
        · intro y hy
          rw [H.mem_neighborFinset] at hy
          exact ⟨y.1, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x.1 y.1).mpr hy, y.2⟩, rfl⟩
      -- Cross-edge sum A -> B equals B -> A, which is <= sum_{w in B} deg(w)
      have h_cross : ∑ u ∈ A, (G.neighborFinset u ∩ B).card ≤ ∑ w ∈ B, G.degree w := by
        have h1 : ∀ u ∈ A, (G.neighborFinset u ∩ B).card = ∑ w ∈ B, if G.Adj u w then 1 else 0 := by
          intro u _
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
          ext w
          simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_filter, and_comm]
        have h2 : ∑ u ∈ A, (G.neighborFinset u ∩ B).card =
            ∑ w ∈ B, (G.neighborFinset w ∩ A).card := by
          calc
            ∑ u ∈ A, (G.neighborFinset u ∩ B).card
                = ∑ u ∈ A, ∑ w ∈ B, if G.Adj u w then 1 else 0 := Finset.sum_congr rfl h1
            _ = ∑ w ∈ B, ∑ u ∈ A, if G.Adj u w then 1 else 0 := Finset.sum_comm
            _ = ∑ w ∈ B, ∑ u ∈ A, if G.Adj w u then 1 else 0 := by
                  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
                  by_cases hadj : G.Adj u w
                  · simp only [hadj, hadj.symm, ↓reduceIte]
                  · have hnot : ¬ G.Adj w u := fun h => hadj h.symm
                    simp only [hadj, hnot, ↓reduceIte]
            _ = ∑ w ∈ B, (G.neighborFinset w ∩ A).card := by
                  refine Finset.sum_congr rfl fun w _ => ?_
                  rw [Finset.sum_boole, Nat.cast_id]
                  congr 1
                  ext u
                  simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_filter, and_comm]
        rw [h2]
        refine Finset.sum_le_sum fun w _ => ?_
        rw [← G.card_neighborFinset_eq_degree w]
        exact Finset.card_le_card Finset.inter_subset_left
      -- Sum of degrees over B is <= B.card * d
      have hB_deg : ∑ w ∈ B, G.degree w ≤ B.card * d := by
        calc
          ∑ w ∈ B, G.degree w ≤ ∑ _w ∈ B, d :=
            Finset.sum_le_sum fun w _ => hv_max w (Finset.mem_univ w)
          _ = B.card * d := by simp
      -- Split total degree sum 2 * |E(G)|
      have h_split : 2 * G.edgeFinset.card ≤ 2 * H.edgeFinset.card + 2 * (B.card * d) := by
        have htot : 2 * G.edgeFinset.card = (∑ u ∈ A, G.degree u) + (∑ w ∈ B, G.degree w) := by
          rw [← G.sum_degrees_eq_twice_card_edges, ← hAB_union,
            Finset.sum_union hAB_disj]
        have hA_deg : ∑ u ∈ A, G.degree u =
            (∑ u ∈ A, (G.neighborFinset u ∩ A).card) + (∑ u ∈ A, (G.neighborFinset u ∩ B).card) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← G.card_neighborFinset_eq_degree u]
          have hdisj : Disjoint (G.neighborFinset u ∩ A) (G.neighborFinset u ∩ B) :=
            Finset.disjoint_of_subset_left Finset.inter_subset_right
              (Finset.disjoint_of_subset_right Finset.inter_subset_right hAB_disj)
          rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
            hAB_union, Finset.inter_univ]
        omega
      -- Final algebraic inequality:
      -- (k + 1) * (2 * (k + 2) * |E(G)|) <= (k + 1)^2 * n^2 because difference is ((k+1)*n - (k+2)*d)^2 >= 0
      have h_edge_le : G.edgeFinset.card ≤ H.edgeFinset.card + B.card * d := by omega
      have h_z : ((k + 1 : ℤ) * (2 * (k + 2 : ℤ) * (G.edgeFinset.card : ℤ))) ≤
          (k + 1 : ℤ) * ((k + 1 : ℤ) * (n : ℤ) ^ 2) := by
        have h1 : (G.edgeFinset.card : ℤ) ≤ (H.edgeFinset.card : ℤ) + (B.card : ℤ) * (d : ℤ) := by
          exact_mod_cast h_edge_le
        have h2 : 2 * (k + 1 : ℤ) * (H.edgeFinset.card : ℤ) ≤ (k : ℤ) * (d : ℤ) ^ 2 := by
          exact_mod_cast hH_bound
        have h3 : (d : ℤ) + (B.card : ℤ) = (n : ℤ) := by exact_mod_cast hAB_card
        have hB_eq : (B.card : ℤ) = (n : ℤ) - (d : ℤ) := by linarith
        have hsq : (0 : ℤ) ≤ ((k + 1 : ℤ) * (n : ℤ) - (k + 2 : ℤ) * (d : ℤ)) ^ 2 := sq_nonneg _
        have h1m : 2 * (k + 1 : ℤ) * (k + 2 : ℤ) * (G.edgeFinset.card : ℤ) ≤
            2 * (k + 1 : ℤ) * (k + 2 : ℤ) * ((H.edgeFinset.card : ℤ) + (B.card : ℤ) * (d : ℤ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h2m : (k + 2 : ℤ) * (2 * (k + 1 : ℤ) * (H.edgeFinset.card : ℤ)) ≤
            (k + 2 : ℤ) * ((k : ℤ) * (d : ℤ) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        calc
          (k + 1 : ℤ) * (2 * (k + 2 : ℤ) * (G.edgeFinset.card : ℤ))
              = 2 * (k + 1 : ℤ) * (k + 2 : ℤ) * (G.edgeFinset.card : ℤ) := by ring
          _ ≤ 2 * (k + 1 : ℤ) * (k + 2 : ℤ) * ((H.edgeFinset.card : ℤ) + ((n : ℤ) - (d : ℤ)) * (d : ℤ)) := by
                rw [← hB_eq]; exact h1m
          _ = (k + 2 : ℤ) * (2 * (k + 1 : ℤ) * (H.edgeFinset.card : ℤ)) +
                2 * (k + 1 : ℤ) * (k + 2 : ℤ) * ((n : ℤ) - (d : ℤ)) * (d : ℤ) := by ring
          _ ≤ (k + 2 : ℤ) * ((k : ℤ) * (d : ℤ) ^ 2) +
                2 * (k + 1 : ℤ) * (k + 2 : ℤ) * ((n : ℤ) - (d : ℤ)) * (d : ℤ) := by linarith [h2m]
          _ = (k + 1 : ℤ) * ((k + 1 : ℤ) * (n : ℤ) ^ 2) -
                ((k + 1 : ℤ) * (n : ℤ) - (k + 2 : ℤ) * (d : ℤ)) ^ 2 := by ring
          _ ≤ (k + 1 : ℤ) * ((k + 1 : ℤ) * (n : ℤ) ^ 2) := by linarith [hsq]
      have h_nat : (k + 1) * (2 * (k + 2) * G.edgeFinset.card) ≤ (k + 1) * ((k + 1) * n ^ 2) := by
        exact_mod_cast h_z
      exact Nat.le_of_mul_le_mul_left h_nat (Nat.succ_pos k)

/-- **Turan's Extremal Graph Theorem (1941)**:
    Every `K_{r+1}`-free simple graph on `n` vertices (`r ≥ 1`) has at most
    `((r - 1) / (2 * r)) * n^2` edges, expressed cleanly in exact integer arithmetic as
    `2 * r * G.edgeFinset.card ≤ (r - 1) * (Fintype.card V)^2`. -/
theorem turan_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : 1 ≤ r) (hcf : G.CliqueFree (r + 1)) :
    2 * r * G.edgeFinset.card ≤ (r - 1) * (Fintype.card V) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simpa using turan_aux k G hcf

/-- The complete `r`-partite **Turan graph** `T(n, r)` on `Fin n`: two vertices are adjacent
    iff they lie in distinct residue classes modulo `r`. -/
def turanGraph (n r : ℕ) : SimpleGraph (Fin n) :=
  (⊤ : SimpleGraph ℕ).comap (fun x : Fin n => x.val % r)

instance turanGraphDecidableRel (n r : ℕ) : DecidableRel (turanGraph n r).Adj :=
  fun x y => inferInstanceAs (Decidable (x.val % r ≠ y.val % r))

/-- **Turan Graph Clique-Freeness**: `T(n, r)` is `K_{r+1}`-free for every `r ≥ 1`. -/
theorem turanGraph_cliqueFree (n r : ℕ) (hr : 1 ≤ r) :
    (turanGraph n r).CliqueFree (r + 1) := by
  intro s hs
  have hr_pos : 0 < r := hr
  let f : Fin n → Fin r := fun x => ⟨x.val % r, Nat.mod_lt x.val hr_pos⟩
  have hlt : (Finset.univ : Finset (Fin r)).card < s.card := by
    rw [Finset.card_univ, Fintype.card_fin, hs.card_eq]
    omega
  obtain ⟨x, hx, y, hy, hxy, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun x _ => Finset.mem_univ (f x))
  have hmod : x.val % r = y.val % r := congrArg Fin.val hfeq
  exact hs.isClique hx hy hxy hmod

/-- **Exact Sharpness of Turan's Theorem**:
    When `n = r * q` (`r ≥ 1`), the Turan graph `T(r * q, r)` achieves EXACT equality
    `2 * r * (turanGraph (r * q) r).edgeFinset.card = (r - 1) * (r * q)^2`. -/
theorem turanGraph_exact_edges (q r : ℕ) (hr : 1 ≤ r) :
    2 * r * (turanGraph (r * q) r).edgeFinset.card = (r - 1) * (r * q) ^ 2 := by
  have hr_pos : 0 < r := hr
  let G := turanGraph (r * q) r
  have hdeg : ∀ x : Fin (r * q), G.degree x = (r - 1) * q := by
    intro x
    rw [← G.card_neighborFinset_eq_degree x]
    let same : Finset (Fin (r * q)) := Finset.univ.filter (fun y => y.val % r = x.val % r)
    have hdisj : Disjoint (G.neighborFinset x) same := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rw [G.mem_neighborFinset] at hy1
      rw [Finset.mem_filter] at hy2
      exact hy1 hy2.2.symm
    have hunion : G.neighborFinset x ∪ same = Finset.univ := by
      ext y
      simp only [Finset.mem_union, G.mem_neighborFinset, same, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      change x.val % r ≠ y.val % r ∨ y.val % r = x.val % r
      tauto
    have hsame_card : same.card = q := by
      have hcard_fin : (Finset.univ : Finset (Fin q)).card = q := by
        rw [Finset.card_univ, Fintype.card_fin]
      refine Eq.trans ?_ hcard_fin
      refine Finset.card_bij
        (fun y _ => (⟨y.val / r, (Nat.div_lt_iff_lt_mul hr_pos).mpr (lt_of_lt_of_eq y.isLt (mul_comm r q))⟩ : Fin q))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro y1 hy1 y2 hy2 hdiv
        rw [Finset.mem_filter] at hy1 hy2
        have hd : y1.val / r = y2.val / r := congrArg Fin.val hdiv
        have hm : y1.val % r = y2.val % r := hy1.2.trans hy2.2.symm
        ext
        have h1 := Nat.div_add_mod y1.val r
        have h2 := Nat.div_add_mod y2.val r
        rw [← h1, ← h2, hd, hm]
      · intro j _
        have hlt : j.val * r + x.val % r < r * q := by
          have hxm : x.val % r < r := Nat.mod_lt x.val hr_pos
          have hj : j.val + 1 ≤ q := j.isLt
          nlinarith
        refine ⟨⟨j.val * r + x.val % r, hlt⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt x.val hr_pos)]
        · ext
          dsimp only
          rw [mul_comm j.val r, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt (Nat.mod_lt x.val hr_pos), add_zero]
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hsame_card] at hsum
    have hmul : (r - 1) * q + q = r * q := by
      cases r with
      | zero => omega
      | succ r' => simp [Nat.add_mul]
    omega
  have htwice : 2 * G.edgeFinset.card = (r * q) * ((r - 1) * q) := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      ∑ x : Fin (r * q), G.degree x = ∑ _x : Fin (r * q), (r - 1) * q :=
        Finset.sum_congr rfl fun x _ => hdeg x
      _ = (r * q) * ((r - 1) * q) := by simp
  calc
    2 * r * G.edgeFinset.card = r * (2 * G.edgeFinset.card) := by ring
    _ = r * ((r * q) * ((r - 1) * q)) := by rw [htwice]
    _ = (r - 1) * (r * q) ^ 2 := by ring

end TuranExtremal
