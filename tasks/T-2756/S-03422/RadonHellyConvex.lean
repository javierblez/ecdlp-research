import Mathlib

/-!
# Radon's Partition Theorem (1921) & Helly's Intersection Theorem (1923) in ℝ^d

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `radon_partition_theorem`: Every collection of `d + 2` points `x : Fin (d + 2) → (Fin d → ℝ)`
   in `ℝ^d` can be partitioned into two nonempty disjoint subsets `I, J` (`I ∪ J = univ`,
   `Disjoint I J`) whose convex hulls intersect (`∃ p, p ∈ convexHull ℝ (x '' I) ∧
   p ∈ convexHull ℝ (x '' J)`), proved via linear dependence of augmented vectors in `ℝ^{d+1}`.
2. `helly_d_plus_two`: Every family of `d + 2` convex sets in `ℝ^d` in which every `d + 1` sets
   intersect has a common point in all `d + 2` sets (deduced directly from Radon's theorem).
3. `helly_intersection_theorem`: For every `m ≥ d + 1`, every family of `m` convex sets in `ℝ^d`
   such that every `(d + 1)`-subfamily has nonempty intersection has nonempty total intersection
   `∃ z, ∀ i : Fin m, z ∈ C i`.
-/

namespace RadonHellyConvex

open Finset

/-- **Radon's Partition Theorem (1921)**:
    Any `d + 2` points in `ℝ^d` admit a partition into two disjoint subsets whose convex hulls
    share a common point. -/
theorem radon_partition_theorem (d : ℕ) (x : Fin (d + 2) → (Fin d → ℝ)) :
    ∃ (I J : Finset (Fin (d + 2))) (p : Fin d → ℝ),
      I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧ I ∪ J = Finset.univ ∧
      p ∈ convexHull ℝ (x '' (I : Set (Fin (d + 2)))) ∧
      p ∈ convexHull ℝ (x '' (J : Set (Fin (d + 2)))) := by
  classical
  -- Augmented vectors v i = (x i, 1) in Fin (d + 1) → ℝ
  let v : Fin (d + 2) → (Fin (d + 1) → ℝ) := fun i j =>
    if h : j.val < d then x i ⟨j.val, h⟩ else 1
  have hnot_li : ¬ LinearIndependent ℝ v := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_pi] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨c, hcsum, i₀, hi₀_ne⟩ := hnot_li
  have hsum_c : ∑ i : Fin (d + 2), c i = 0 := by
    have hlast := congrFun hcsum ⟨d, Nat.lt_succ_self d⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
      lt_irrefl, ↓reduceDIte, mul_one] at hlast
    exact hlast
  have hsum_x : ∑ i : Fin (d + 2), c i • x i = 0 := by
    ext j
    have hj := congrFun hcsum ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
      j.isLt, ↓reduceDIte] at hj
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hj
  let I : Finset (Fin (d + 2)) := Finset.univ.filter (fun i => 0 < c i)
  let J : Finset (Fin (d + 2)) := Iᶜ
  have hdisj : Disjoint I J := disjoint_compl_right
  have hunion : I ∪ J = Finset.univ := Finset.union_compl I
  have hI_pos : ∀ i ∈ I, 0 < c i := fun i hi => (Finset.mem_filter.mp hi).2
  have hJ_nonpos : ∀ i ∈ J, c i ≤ 0 := by
    intro i hi
    have hni : i ∉ I := Finset.mem_compl.mp hi
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hni
    linarith
  have hsplit_c : (∑ i ∈ I, c i) + (∑ i ∈ J, c i) = 0 := by
    rw [← Finset.sum_union hdisj, hunion, hsum_c]
  set S : ℝ := ∑ i ∈ I, c i
  have hI_ne : I.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hS0 : S = 0 := by simp [S, hempty]
    have hJ0 : ∑ i ∈ J, c i = 0 := by linarith
    have hall0 : ∀ i ∈ J, c i = 0 := by
      have hneg : ∑ i ∈ J, (-c i) = 0 := by rw [Finset.sum_neg_distrib, hJ0, neg_zero]
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => neg_nonneg.mpr (hJ_nonpos i hi))).mp hneg
      intro i hi; linarith [h i hi]
    have hi₀_J : i₀ ∈ J := by
      rw [Finset.mem_compl, hempty]; exact Finset.notMem_empty _
    exact hi₀_ne (hall0 i₀ hi₀_J)
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i hi => hI_pos i hi) hI_ne
  have hsum_J_neg : ∑ i ∈ J, (-c i) = S := by
    rw [Finset.sum_neg_distrib]
    linarith
  have hJ_ne : J.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum_J_neg
    linarith
  let p : Fin d → ℝ := ∑ i ∈ I, (c i / S) • x i
  have hp_eq_J : p = ∑ i ∈ J, ((-c i) / S) • x i := by
    have hsplit_x : (∑ i ∈ I, c i • x i) + (∑ i ∈ J, c i • x i) = 0 := by
      rw [← Finset.sum_union hdisj, hunion, hsum_x]
    have hneg_x : ∑ i ∈ I, c i • x i = ∑ i ∈ J, (-c i) • x i := by
      have h1 : ∑ i ∈ J, (-c i) • x i = -(∑ i ∈ J, c i • x i) := by
        simp [neg_smul, Finset.sum_neg_distrib]
      rw [h1]
      exact eq_neg_of_add_eq_zero_left hsplit_x
    calc
      p = S⁻¹ • (∑ i ∈ I, c i • x i) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul, div_eq_inv_mul]
      _ = S⁻¹ • (∑ i ∈ J, (-c i) • x i) := by rw [hneg_x]
      _ = ∑ i ∈ J, ((-c i) / S) • x i := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul, div_eq_inv_mul]
  have hp_I : p ∈ convexHull ℝ (x '' (I : Set (Fin (d + 2)))) := by
    refine (convex_convexHull ℝ (x '' (I : Set (Fin (d + 2))))).sum_mem
      (fun i hi => div_nonneg (le_of_lt (hI_pos i hi)) (le_of_lt hS_pos)) ?_ ?_
    · rw [← Finset.sum_div, div_self (ne_of_gt hS_pos)]
    · intro i hi
      exact subset_convexHull ℝ _ ⟨i, Finset.mem_coe.mpr hi, rfl⟩
  have hp_J : p ∈ convexHull ℝ (x '' (J : Set (Fin (d + 2)))) := by
    rw [hp_eq_J]
    refine (convex_convexHull ℝ (x '' (J : Set (Fin (d + 2))))).sum_mem
      (fun i hi => div_nonneg (neg_nonneg.mpr (hJ_nonpos i hi)) (le_of_lt hS_pos)) ?_ ?_
    · rw [← Finset.sum_div, hsum_J_neg, div_self (ne_of_gt hS_pos)]
    · intro i hi
      exact subset_convexHull ℝ _ ⟨i, Finset.mem_coe.mpr hi, rfl⟩
  exact ⟨I, J, p, hI_ne, hJ_ne, hdisj, hunion, hp_I, hp_J⟩

/-- **Helly's Theorem Base Step (`d + 2` sets)**:
    If `d + 2` convex sets in `ℝ^d` have the property that every `d + 1` of them intersect,
    then all `d + 2` sets share a common point (proved directly from Radon's partition theorem). -/
theorem helly_d_plus_two (d : ℕ) (C : Fin (d + 2) → Set (Fin d → ℝ))
    (hconv : ∀ i, Convex ℝ (C i))
    (hsub : ∀ i : Fin (d + 2), ∃ y : Fin d → ℝ, ∀ j : Fin (d + 2), j ≠ i → y ∈ C j) :
    ∃ z : Fin d → ℝ, ∀ i : Fin (d + 2), z ∈ C i := by
  classical
  let x : Fin (d + 2) → (Fin d → ℝ) := fun i => Classical.choose (hsub i)
  have hx : ∀ i j, j ≠ i → x i ∈ C j := fun i => Classical.choose_spec (hsub i)
  obtain ⟨I, J, p, _, _, hdisj, hunion, hpI, hpJ⟩ := radon_partition_theorem d x
  refine ⟨p, fun r => ?_⟩
  have hr_mem : r ∈ I ∪ J := by rw [hunion]; exact Finset.mem_univ r
  rcases Finset.mem_union.mp hr_mem with hrI | hrJ
  · have hJ_sub : x '' (J : Set (Fin (d + 2))) ⊆ C r := by
      rintro _ ⟨j, hj, rfl⟩
      have hne : r ≠ j := fun heq =>
        Finset.disjoint_left.mp hdisj hrI (heq ▸ Finset.mem_coe.mp hj)
      exact hx j r hne
    exact convexHull_min hJ_sub (hconv r) hpJ
  · have hI_sub : x '' (I : Set (Fin (d + 2))) ⊆ C r := by
      rintro _ ⟨i, hi, rfl⟩
      have hne : r ≠ i := fun heq =>
        Finset.disjoint_right.mp hdisj hrJ (heq ▸ Finset.mem_coe.mp hi)
      exact hx i r hne
    exact convexHull_min hI_sub (hconv r) hpI

private lemma helly_aux (d : ℕ) :
    ∀ (k : ℕ) (C : Fin (d + 1 + k) → Set (Fin d → ℝ)),
      (∀ i, Convex ℝ (C i)) →
      (∀ S : Finset (Fin (d + 1 + k)), S.card = d + 1 → ∃ y, ∀ i ∈ S, y ∈ C i) →
      ∃ z : Fin d → ℝ, ∀ i : Fin (d + 1 + k), z ∈ C i := by
  intro k
  induction k with
  | zero =>
    intro C _ hsub
    obtain ⟨z, hz⟩ := hsub Finset.univ (by simp)
    exact ⟨z, fun i => hz i (Finset.mem_univ i)⟩
  | succ k ih =>
    intro C hconv hsub
    set m : ℕ := d + 1 + k
    have hm_pos : 0 < m := by omega
    -- Merge the last two sets C(m-1) and C(m) into a single convex set D(m-1)
    let emb : Fin m → Fin (m + 1) := Fin.castSucc
    let last_m : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
    let D : Fin m → Set (Fin d → ℝ) := fun j =>
      if j = last_m then C (emb last_m) ∩ C (Fin.last m) else C (emb j)
    have hD_conv : ∀ j : Fin m, Convex ℝ (D j) := by
      intro j
      dsimp only [D]
      split_ifs
      · exact (hconv _).inter (hconv _)
      · exact hconv _
    have hD_sub : ∀ S : Finset (Fin m), S.card = d + 1 → ∃ y, ∀ j ∈ S, y ∈ D j := by
      intro S hScard
      by_cases hlast : last_m ∈ S
      · -- S maps to a (d+2)-subfamily of C; apply helly_d_plus_two!
        let T : Finset (Fin (m + 1)) := insert (Fin.last m) (S.map Fin.castSuccEmb)
        have hlast_not_in : Fin.last m ∉ S.map Fin.castSuccEmb := by
          intro hmem
          rcases Finset.mem_map.mp hmem with ⟨j, _, hj⟩
          exact Fin.castSucc_ne_last j hj
        have hT_card : T.card = d + 2 := by
          rw [Finset.card_insert_of_notMem hlast_not_in, Finset.card_map, hScard]
        let eT : Fin (d + 2) ≃ {i : Fin (m + 1) // i ∈ T} :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT_card])).symm
        let CT : Fin (d + 2) → Set (Fin d → ℝ) := fun a => C (eT a).1
        have hCT_conv : ∀ a, Convex ℝ (CT a) := fun a => hconv (eT a).1
        have hCT_sub : ∀ a : Fin (d + 2), ∃ y, ∀ b : Fin (d + 2), b ≠ a → y ∈ CT b := by
          intro a
          let U : Finset (Fin (m + 1)) := T.erase (eT a).1
          have hU_card : U.card = d + 1 := by
            rw [Finset.card_erase_of_mem (eT a).2, hT_card]
            omega
          obtain ⟨y, hy⟩ := hsub U hU_card
          refine ⟨y, fun b hba => ?_⟩
          have hne_val : (eT b).1 ≠ (eT a).1 := fun heq => hba (eT.injective (Subtype.ext heq))
          exact hy (eT b).1 (Finset.mem_erase.mpr ⟨hne_val, (eT b).2⟩)
        obtain ⟨y, hy⟩ := helly_d_plus_two d CT hCT_conv hCT_sub
        refine ⟨y, fun j hjS => ?_⟩
        have hy_T : ∀ i ∈ T, y ∈ C i := fun i hi => by
          have := hy (eT.symm ⟨i, hi⟩)
          simpa only [CT, Equiv.apply_symm_apply] using this
        dsimp only [D]
        split_ifs with hjl
        · subst hjl
          refine ⟨hy_T (emb last_m) ?_, hy_T (Fin.last m) (Finset.mem_insert_self _ _)⟩
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨last_m, hjS, rfl⟩)
        · exact hy_T (emb j) (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hjS, rfl⟩))
      · obtain ⟨y, hy⟩ := hsub (S.map Fin.castSuccEmb) (by rw [Finset.card_map, hScard])
        refine ⟨y, fun j hjS => ?_⟩
        have hne : j ≠ last_m := fun heq => hlast (heq ▸ hjS)
        dsimp only [D]
        simp only [hne, ↓reduceIte]
        exact hy (emb j) (Finset.mem_map.mpr ⟨j, hjS, rfl⟩)
    obtain ⟨z, hz⟩ := ih D hD_conv hD_sub
    refine ⟨z, fun i => ?_⟩
    by_cases hlast : i = Fin.last m
    · subst hlast
      have h := hz last_m
      simp only [D, ↓reduceIte] at h
      exact h.2
    · let j : Fin m := i.castPred hlast
      have hj_eq : emb j = i := Fin.castSucc_castPred i hlast
      have h := hz j
      dsimp only [D] at h
      split_ifs at h with hjl
      · rw [← hj_eq, hjl]; exact h.1
      · rw [← hj_eq]; exact h

/-- **Helly's Intersection Theorem (1923)**:
    For every `m ≥ d + 1` and every family `C : Fin m → Set (Fin d → ℝ)` of `m` convex subsets
    of `ℝ^d`, if every `(d + 1)`-subfamily has nonempty intersection, then all `m` sets share
    a common point `z ∈ ⋂ i, C i`. -/
theorem helly_intersection_theorem (d m : ℕ) (hm : d + 1 ≤ m)
    (C : Fin m → Set (Fin d → ℝ))
    (hconv : ∀ i, Convex ℝ (C i))
    (hsub : ∀ S : Finset (Fin m), S.card = d + 1 → ∃ y : Fin d → ℝ, ∀ i ∈ S, y ∈ C i) :
    ∃ z : Fin d → ℝ, ∀ i : Fin m, z ∈ C i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact helly_aux d k C hconv hsub

end RadonHellyConvex
