import Mathlib.Tactic

/-!
# Birkhoff Ergodic Cocycle, von Neumann Shift Mean, Poincare Recurrence, and Rokhlin

Formalizes the Birkhoff ergodic sum cocycle and coboundary telescoping identities,
exact mean-ergodic shift invariance and `L^2` projection optimality on `Fin n`,
finite Poincare recurrence via pigeonhole for injective maps, Rokhlin tower
measure defect identity, and consecutive Cesaro average stability.
-/

/-- Birkhoff ergodic sum `S_n f(x) = ∑_{k < n} f(T^[k] x)` satisfies both the
    exact cocycle additivity `S_{m+n} f(x) = S_m f(x) + S_n f(T^[m] x)` and
    coboundary telescoping `S_n (g ∘ T - g)(x) = g(T^[n] x) - g(x)`. -/
theorem birkhoff_ergodic_sum_cocycle {α : Type*} {M : Type*} [AddCommGroup M]
    (T : α → α) (f g : α → M) (x : α) (m n : ℕ) :
    let S (k : ℕ) (h : α → M) (y : α) : M := ∑ i ∈ Finset.range k, h (T^[i] y)
    S (m + n) f x = S m f x + S n f (T^[m] x) ∧
    S n (fun y => g (T y) - g y) x = g (T^[n] x) - g x := by
  intro S
  constructor
  · simp only [S, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm m i, Function.iterate_add_apply]
  · induction n with
    | zero => simp [S]
    | succ r ih =>
      simp only [S, Finset.sum_range_succ] at ih ⊢
      rw [ih, Function.iterate_succ_apply']
      abel

/-- von Neumann mean-ergodic projection on the cyclic shift `i ↦ i + 1` over `Fin n`:
    the time average `μ(i) = (1/n) * ∑_k f(i + k)` is constant (equals the space
    average `μ0 = (∑_j f(j)) / n`), and `μ0` uniquely minimizes the `L^2` distance
    `∑_j (f(j) - c)^2` over all constant functions `c`. -/
theorem von_neumann_mean_ergodic_shift (n : ℕ) [NeZero n] (f : Fin n → ℚ)
    (i : Fin n) (c : ℚ) :
    let μ0 := (∑ j : Fin n, f j) / (n : ℚ)
    (∑ k : Fin n, f (i + k)) / (n : ℚ) = μ0 ∧
    (∑ j : Fin n, (f j - c) ^ 2) =
      (∑ j : Fin n, (f j - μ0) ^ 2) + (n : ℚ) * (μ0 - c) ^ 2 := by
  intro μ0
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  constructor
  · simp only [μ0]
    congr 1
    exact Equiv.sum_comp (Equiv.addLeft i) f
  · have hsum_zero : ∑ j : Fin n, (f j - μ0) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul, μ0]
      field_simp [hn]
      ring
    have hexpand : ∀ j : Fin n,
        (f j - c) ^ 2 = (f j - μ0) ^ 2 + 2 * (μ0 - c) * (f j - μ0) + (μ0 - c) ^ 2 := by
      intro j; ring
    simp_rw [hexpand]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_zero]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- Finite Poincare recurrence theorem: for any injective self-map `T : α → α` on a
    finite type `α` and every point `x : α`, there exists a return time `r` with
    `1 ≤ r ≤ Fintype.card α` such that `T^[r] x = x`. -/
theorem poincare_recurrence_pigeonhole {α : Type*} [Fintype α]
    (T : α → α) (hT : Function.Injective T) (x : α) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ Fintype.card α ∧ T^[r] x = x := by
  have hcard : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card α + 1) => T^[k.val] x) hcard
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨j.val - i.val, by omega, by omega, ?_⟩
    have hsplit : T^[j.val] x = T^[i.val] (T^[j.val - i.val] x) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
    exact (hT.iterate i.val) (hsplit.symm.trans heq.symm)
  · refine ⟨i.val - j.val, by omega, by omega, ?_⟩
    have hsplit : T^[i.val] x = T^[j.val] (T^[i.val - j.val] x) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hgt)]
    exact (hT.iterate j.val) (hsplit.symm.trans heq)

/-- Rokhlin tower measure-defect identity: if a base of measure `μB ≥ 0` generates
    a disjoint tower of height `n ≥ 1` with total mass `n * μB ≤ 1` and error
    `ε = 1 - n * μB`, then `0 ≤ ε`, `n * μB + ε = 1`, and for `μB = (1 - ε) / n`
    the mass missed per level is `ε / n`. -/
theorem rokhlin_tower_measure_identity {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n : ℕ) (hn : 1 ≤ n) (μB : K)
    (hB0 : 0 ≤ μB) (hB1 : (n : K) * μB ≤ 1) :
    let ε := 1 - (n : K) * μB
    0 ≤ ε ∧ ε ≤ 1 ∧ (n : K) * μB + ε = 1 ∧ 1 / (n : K) - μB = ε / (n : K) := by
  intro ε
  have hn_pos : (0 : K) < (n : K) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn_ne : (n : K) ≠ 0 := ne_of_gt hn_pos
  have hmul_nn : 0 ≤ (n : K) * μB := mul_nonneg (le_of_lt hn_pos) hB0
  refine ⟨by simp only [ε]; linarith, by simp only [ε]; linarith, by simp only [ε]; ring, ?_⟩
  simp only [ε]
  field_simp [hn_ne]

/-- Consecutive Cesaro average stability bound:
    if `|S| ≤ n * M` and `|x| ≤ M` (`M ≥ 0`), then
    `|(S + x) / (n + 1) - S / n| ≤ 2 * M / (n + 1)`. -/
theorem ergodic_cesaro_difference_bound {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n : ℕ) (hn : 1 ≤ n) (S x M : K)
    (hS : |S| ≤ (n : K) * M) (hx : |x| ≤ M) :
    |(S + x) / ((n : K) + 1) - S / (n : K)| ≤ 2 * M / ((n : K) + 1) := by
  have hn_pos : (0 : K) < (n : K) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn1_pos : (0 : K) < (n : K) + 1 := by linarith
  have hdiff : (S + x) / ((n : K) + 1) - S / (n : K) = (x - S / (n : K)) / ((n : K) + 1) := by
    field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
    ring
  rw [hdiff, abs_div, abs_of_pos hn1_pos]
  apply div_le_div_of_nonneg_right _ (le_of_lt hn1_pos)
  have havg : |S / (n : K)| ≤ M := by
    rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    linarith
  have htri : |x - S / (n : K)| ≤ |x| + |S / (n : K)| := abs_sub x (S / (n : K))
  linarith
