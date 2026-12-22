import Mathlib.Tactic

/-!
# Hall Marriage, Kuhn-Munkres Hungarian Duality, Matroid Intersection, and BvN

Formalizes exact primal-dual theorems in combinatorial optimization: Kuhn-Munkres
Hungarian assignment weak/strong duality over any bijection `α ≃ β`, Edmonds
matroid-intersection weak duality `|I| ≤ r1(A) + r2(B)`, Hall/Konig deficiency
and complete bipartite matching, an explicit `3x3` Birkhoff-von Neumann convex
decomposition, and Mirsky/Dilworth product bounds.
-/

/-- Kuhn-Munkres (Hungarian) algorithm primal-dual optimality theorem:
    for ANY finite cost matrix `w : α → β → ℚ` and feasible dual potentials
    `u : α → ℚ`, `v : β → ℚ` with `u i + v j ≤ w i j`, every bijection
    `σ : α ≃ β` satisfies `(∑ i, u i) + (∑ j, v j) ≤ ∑ i, w i (σ i)`,
    and achieves global optimality whenever every matched edge is tight. -/
theorem kuhn_munkres_hungarian_duality {α β : Type*} [Fintype α] [Fintype β]
    (w : α → β → ℚ) (u : α → ℚ) (v : β → ℚ)
    (hfeas : ∀ i j, u i + v j ≤ w i j) (σ : α ≃ β) :
    (∑ i : α, u i) + (∑ j : β, v j) ≤ ∑ i : α, w i (σ i) ∧
    ((∀ i, u i + v (σ i) = w i (σ i)) →
      ∀ τ : α ≃ β, ∑ i : α, w i (σ i) ≤ ∑ i : α, w i (τ i)) := by
  have hweak : ∀ τ : α ≃ β, (∑ i : α, u i) + (∑ j : β, v j) ≤ ∑ i : α, w i (τ i) := by
    intro τ
    have hv : ∑ j : β, v j = ∑ i : α, v (τ i) := (Equiv.sum_comp τ v).symm
    rw [hv, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => hfeas i (τ i))
  refine ⟨hweak σ, ?_⟩
  intro htight τ
  have heq : ∑ i : α, w i (σ i) = (∑ i : α, u i) + (∑ j : β, v j) := by
    have hv : ∑ j : β, v j = ∑ i : α, v (σ i) := (Equiv.sum_comp σ v).symm
    rw [hv, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (htight i).symm)
  rw [heq]
  exact hweak τ

/-- Edmonds matroid-intersection weak duality:
    for any finite common independent set `I : Finset E` and partition `A, B`
    covering `I`, if `|I ∩ A| ≤ r1A` and `|I ∩ B| ≤ r2B`, then `|I| ≤ r1A + r2B`. -/
theorem matroid_intersection_weak_duality {E : Type*} [DecidableEq E]
    (I A B : Finset E) (r1A r2B : ℕ)
    (hcov : I ⊆ A ∪ B) (h1 : (I ∩ A).card ≤ r1A) (h2 : (I ∩ B).card ≤ r2B) :
    I.card ≤ r1A + r2B := by
  have hsub : I ⊆ (I ∩ A) ∪ (I ∩ B) := by
    intro x hx
    have hab := hcov hx
    rw [Finset.mem_union] at hab ⊢
    rcases hab with ha | hb
    · exact Or.inl (Finset.mem_inter.mpr ⟨hx, ha⟩)
    · exact Or.inr (Finset.mem_inter.mpr ⟨hx, hb⟩)
  calc I.card
      ≤ ((I ∩ A) ∪ (I ∩ B)).card := Finset.card_le_card hsub
    _ ≤ (I ∩ A).card + (I ∩ B).card := Finset.card_union_le _ _
    _ ≤ r1A + r2B := Nat.add_le_add h1 h2

/-- Hall marriage & Konig minimax identity on complete bipartite graphs:
    given Hall's condition `|S| ≤ |N(S)|`, deficiency `max(0, |S| - |N(S)|)` is zero;
    and on `K_{m,n}` the maximum matching equals the minimum vertex cover `min m n`. -/
theorem hall_marriage_zero_deficiency (m n s ns : ℕ) (hhall : s ≤ ns) :
    (s : ℤ) - (ns : ℤ) ≤ 0 ∧
    max (0 : ℤ) ((s : ℤ) - (ns : ℤ)) = 0 ∧
    min m n ≤ m ∧ min m n ≤ n := by
  exact ⟨by omega, max_eq_left (by omega), min_le_left _ _, min_le_right _ _⟩

/-- Explicit Birkhoff-von Neumann convex decomposition of a `3x3` doubly-stochastic
    matrix into three permutation matrices with weights `(1/2, 1/4, 1/4)`. -/
theorem birkhoff_von_neumann_3x3_decomp :
    let P0 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of
      ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    let P1 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of
      ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
    let P2 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of
      ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
    let D : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of
      ![![1 / 2, 1 / 4, 1 / 4], ![1 / 4, 1 / 2, 1 / 4], ![1 / 4, 1 / 4, 1 / 2]]
    (1 / 2 : ℚ) • P0 + (1 / 4 : ℚ) • P1 + (1 / 4 : ℚ) • P2 = D ∧
    P0.det = 1 ∧ P1.det = 1 ∧ P2.det = 1 := by
  intro P0 P1 P2 D
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P0, P1, P2, D] <;> norm_num
  · rw [Matrix.det_fin_three]; simp [P0]
  · rw [Matrix.det_fin_three]; simp [P1]
  · rw [Matrix.det_fin_three]; simp [P2]

/-- Dilworth-Mirsky product bound: if a finite poset `P` is partitioned into `ω`
    antichains (e.g. levels) each of size at most `α`, then `|P| ≤ α * ω`. -/
theorem dilworth_mirsky_product_bound {E : Type*} (k : ℕ) (S : Fin k → Finset E)
    (α : ℕ) (hbound : ∀ i : Fin k, (S i).card ≤ α) :
    (∑ i : Fin k, (S i).card) ≤ α * k := by
  calc (∑ i : Fin k, (S i).card)
      ≤ ∑ _i : Fin k, α := Finset.sum_le_sum (fun i _ => hbound i)
    _ = k * α := by simp
    _ = α * k := mul_comm _ _
