import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Cost-Sensitive Heavy-Atom Ordering, Adaptive Path-Mixture Lower Bound,
  Unit-Cost `T-2394` Specialization, and Residual `Ω(√(r - m))` Barrier in Lean 4

This standalone Lean 4 + Mathlib file solves `T-2409` (`T-0001:R63`) under the exact
disjoint-event ECDLP heavy-atom model over a prime-order group `ZMod r`:

1. **Disjoint-Atom Weighted Expected Work (Including All Failed-Check Costs)**:
   - Models `m` distinct known candidate scalars carrying nonnegative masses `p : Fin m → ℚ`
     with `∑ i, p i < 1` (disjoint events `{x = k_i}` with positive residual tail mass
     `tailMass p = 1 - ∑ i, p i > 0`) and explicit positive checking costs `w : Fin m → ℚ`
     (`∀ i, 0 < w i`).
   - Defines `weightedExpectedWork p w π C` including all failed-check costs:
     `∑ t : Fin m, p (π t) * (∑ j ≤ t, w (π j)) + tailMass p * (∑ j, w j + C)`.
   - `weightedExpectedWork_eq_survival_form`: Proves exact equality with the step-by-step
     survival form `∑ t, w (π t) * (1 - ∑ j < t, p (π j)) + tailMass p * C`.
   - `weightedExpectedWork_example_m3`: Verifies the exact disjoint-atom benchmark
     `m = 3, p = (3/10, 3/10, 3/10), w = (1, 1, 1), C = 10` gives `31/10 = 3.10`.

2. **Exact Decreasing Mass/Cost-Ratio (`p_i / w_i`) Optimality (Smith's Rule)**:
   - `weightedExpectedWork_eq_pairwise`: Expresses fixed-order expected work as an invariant
     diagonal + tail baseline plus the ordered pairwise cross-cost `∑_{i < j} cost_π(i, j)`.
   - `adjacent_swap_diff_exact`: Swapping adjacent positions `a, b` (`b = a + 1`) changes
     expected work by EXACTLY `p (π a) * w (π b) - p (π b) * w (π a)`.
   - `weightedExpectedWork_regret_eq` & `weightedExpectedWork_optimal_of_ratio_antitone`:
     Proves GLOBAL optimality over ALL `π : Equiv.Perm (Fin m)` for any permutation `π₀` with
     decreasing mass/cost ratios `p (π₀ t₂) / w (π₀ t₂) ≤ p (π₀ t₁) / w (π₀ t₁)` (`t₁ ≤ t₂`),
     together with the exact nonnegative pairwise-inversion regret formula.
   - `exists_optimal_perm`: Proves existence of a global minimizer `π₀ : Equiv.Perm (Fin m)`
     over all `m!` permutations whose ratios `p (π₀ t) / w (π₀ t)` are antitone.

3. **Exact Unit-Cost Specialization Recovering `T-2394`**:
   - `unit_cost_weightedExpectedWork_eq`: At `w = fun _ => 1`, recovers the exact `T-2394`
     formula `∑ t, (t.val + 1) * p (π t) + tailMass p * (m + C)`.
   - `unit_cost_descending_mass_optimal`: Specializes global ratio optimality at `w = 1`
     to recover descending-mass (`Antitone (p ∘ π₀)`) optimality.

4. **Finite Path-Mixture & Inductive Adaptive Decision-Tree Lower Bounds**:
   - `adaptive_path_mixture_lower_bound`: Any finite probability mixture `∑ ω, μ ω * W(π_ω)`
     over adaptive checking permutations cannot beat the deterministic `p/w`-sorted order `π₀`.
   - Defines an explicit inductive `AdaptivePolicy m` (with branching on hit vs miss and
     optional early abort to the residual solver `C`), proves `policyWork_ofPerm_eq` (matching
     `weightedExpectedWork`), proves `policyWork_tail_floor` (`tailMass p * C ≤ policyWork`
     unconditionally for EVERY adaptive policy, even with early aborts or re-checks), proves
     `adaptive_tree_mixture_tail_floor` for finite mixtures of arbitrary adaptive policies,
     and proves `check_vs_fallback_threshold` characterizing when checking atom `a` beats
     immediate fallback (`w a * M ≤ p a * C`).

5. **Finite Generic-Group Residual Square-Root Lower Bound (`Ω(√(r - m))`)**:
   - Models `m` known heavy atoms `Atoms : Finset (ZMod r)` (`Atoms.card = m < r`) and
     residual set `Residual = Finset.univ \ Atoms` (`|Residual| = r - m`) under prime `r`.
   - `residual_ggm_recovered_card_le` & `residual_ggm_cond_prob_le`: Any `T`-query generic-group
     solver on `Residual` recovers at most `1 + C(T + 2, 2)` residual secrets, so
     `Pr[succ | Residual] ≤ (1 + C(T + 2, 2)) / (r - m)`.
   - `residual_ggm_sqrt_query_barrier`: Reaching conditional success probability `≥ δ > 0`
     requires `Real.sqrt (δ * (r - m : ℝ)) ≤ (T : ℝ) + 2` (at `δ = 1/2`:
     `Real.sqrt ((r - m : ℝ) / 2) ≤ (T : ℝ) + 2`).
   - `residual_ggm_expected_work_lower_bound` & `unified_cost_sensitive_residual_barrier`:
     Derives the finite expected-query lower bound `E[T | Residual] ≥ (q + 1) * (1 - (1 + C(q + 2, 2)) / (r - m))`
     for every cutoff `q`, instantiates the `Ω(√(r - m))` residual floor, and plugs it into
     the weighted atom-checking and adaptive path-mixture lower bounds.
-/

namespace CostSensitiveHeavyAtomECDLP

-- ============================================================================
-- Section 1: Disjoint-Atom Weighted Expected Work (Including Failed-Check Costs)
-- ============================================================================

/-- Residual tail probability mass `1 - ∑ i, p i` on the `r - m` unknown scalars. -/
def tailMass {m : ℕ} (p : Fin m → ℚ) : ℚ :=
  1 - ∑ i : Fin m, p i

/-- Cumulative checking cost `∑_{j ≤ t} w (π j)` paid if the secret is found at position `t`. -/
def prefixCost {m : ℕ} (w : Fin m → ℚ) (π : Equiv.Perm (Fin m)) (t : Fin m) : ℚ :=
  ∑ j : Fin m, if j ≤ t then w (π j) else 0

/-- Exact fixed-order expected work under the disjoint heavy-atom model, including ALL
    failed-check costs on both matched atoms and the residual tail event:
    `∑_t p(π t) * (∑_{j ≤ t} w(π j)) + (1 - ∑_i p_i) * (∑_j w_j + C)`. -/
def weightedExpectedWork {m : ℕ} (p w : Fin m → ℚ) (π : Equiv.Perm (Fin m)) (C : ℚ) : ℚ :=
  (∑ t : Fin m, p (π t) * prefixCost w π t) + tailMass p * ((∑ j : Fin m, w j) + C)

/-- Step-by-step survival-probability form of fixed-order expected work:
    at step `t`, atom `π t` is checked iff none of the earlier atoms `π j` (`j < t`) matched,
    which occurs with disjoint survival probability `1 - ∑_{j < t} p (π j)`. -/
def survivalExpectedWork {m : ℕ} (p w : Fin m → ℚ) (π : Equiv.Perm (Fin m)) (C : ℚ) : ℚ :=
  (∑ t : Fin m, w (π t) * (1 - ∑ j : Fin m, if j < t then p (π j) else 0)) + tailMass p * C

/-- Exact algebraic identity between the prefix-cost form and the survival-probability form. -/
theorem weightedExpectedWork_eq_survival_form {m : ℕ} (p w : Fin m → ℚ)
    (π : Equiv.Perm (Fin m)) (C : ℚ) :
    weightedExpectedWork p w π C = survivalExpectedWork p w π C := by
  unfold weightedExpectedWork survivalExpectedWork prefixCost tailMass
  have hsum_p : (∑ j : Fin m, p (π j)) = ∑ i : Fin m, p i :=
    Equiv.sum_comp π p
  have hsum_w : (∑ j : Fin m, w (π j)) = ∑ j : Fin m, w j :=
    Equiv.sum_comp π w
  have hpart : ∀ j : Fin m,
      1 - (∑ t : Fin m, if t < j then p (π t) else 0) =
      (1 - ∑ i : Fin m, p i) + (∑ t : Fin m, if j ≤ t then p (π t) else 0) := by
    intro j
    have hsplit : (∑ t : Fin m, if t < j then p (π t) else 0) +
        (∑ t : Fin m, if j ≤ t then p (π t) else 0) = ∑ t : Fin m, p (π t) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : t < j
      · have hnot : ¬ (j ≤ t) := not_le.mpr h
        simp [h, hnot]
      · have hle : j ≤ t := le_of_not_gt h
        simp [h, hle]
    linarith [hsum_p]
  have hsurv :
      (∑ j : Fin m, w (π j) * (1 - ∑ t : Fin m, if t < j then p (π t) else 0)) =
      (1 - ∑ i : Fin m, p i) * (∑ j : Fin m, w j) +
      ∑ t : Fin m, p (π t) * (∑ j : Fin m, if j ≤ t then w (π j) else 0) := by
    calc
      (∑ j : Fin m, w (π j) * (1 - ∑ t : Fin m, if t < j then p (π t) else 0))
        = ∑ j : Fin m, (w (π j) * (1 - ∑ i : Fin m, p i) +
            w (π j) * (∑ t : Fin m, if j ≤ t then p (π t) else 0)) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hpart j, mul_add]
      _ = (∑ j : Fin m, w (π j) * (1 - ∑ i : Fin m, p i)) +
            ∑ j : Fin m, w (π j) * (∑ t : Fin m, if j ≤ t then p (π t) else 0) := by
            rw [Finset.sum_add_distrib]
      _ = (1 - ∑ i : Fin m, p i) * (∑ j : Fin m, w j) +
            ∑ j : Fin m, ∑ t : Fin m, if j ≤ t then p (π t) * w (π j) else 0 := by
            congr 1
            · rw [← Finset.sum_mul, hsum_w, mul_comm]
            · apply Finset.sum_congr rfl
              intro j _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro t _
              split_ifs <;> ring
      _ = (1 - ∑ i : Fin m, p i) * (∑ j : Fin m, w j) +
            ∑ t : Fin m, ∑ j : Fin m, if j ≤ t then p (π t) * w (π j) else 0 := by
            congr 1
            exact Finset.sum_comm
      _ = (1 - ∑ i : Fin m, p i) * (∑ j : Fin m, w j) +
            ∑ t : Fin m, p (π t) * (∑ j : Fin m, if j ≤ t then w (π j) else 0) := by
            congr 1
            apply Finset.sum_congr rfl
            intro t _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            split_ifs <;> ring
  rw [hsurv]
  ring

-- ============================================================================
-- Section 2: Pairwise Decomposition, Adjacent Swaps, & Global `p_i/w_i` Optimality
-- ============================================================================

/-- Exact unordered-pair decomposition of `weightedExpectedWork`:
    `W(π) = (∑_i p_i * w_i) + tailMass p * (∑_j w_j + C) + ∑_{i < j} pairCost(π, i, j)`,
    where for each unordered pair `i < j`, `pairCost` is `p_j * w_i` if `π⁻¹ i < π⁻¹ j`
    and `p_i * w_j` if `π⁻¹ j < π⁻¹ i`. -/
theorem weightedExpectedWork_eq_pairwise {m : ℕ} (p w : Fin m → ℚ)
    (π : Equiv.Perm (Fin m)) (C : ℚ) :
    weightedExpectedWork p w π C =
      (∑ i : Fin m, p i * w i) + tailMass p * ((∑ j : Fin m, w j) + C) +
      ∑ i : Fin m, ∑ j : Fin m,
        if i < j then (if π.symm i < π.symm j then p j * w i else p i * w j) else 0 := by
  unfold weightedExpectedWork prefixCost
  have hmain :
      (∑ t : Fin m, p (π t) * (∑ s : Fin m, if s ≤ t then w (π s) else 0)) =
      (∑ i : Fin m, p i * w i) +
      ∑ i : Fin m, ∑ j : Fin m,
        if i < j then (if π.symm i < π.symm j then p j * w i else p i * w j) else 0 := by
    have h1 :
        (∑ t : Fin m, p (π t) * (∑ s : Fin m, if s ≤ t then w (π s) else 0)) =
        ∑ t : Fin m, ∑ s : Fin m, if s ≤ t then p (π t) * w (π s) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      split_ifs <;> ring
    rw [h1]
    -- Reindex (t, s) via (a, b) = (π t, π s)
    have h2 :
        (∑ t : Fin m, ∑ s : Fin m, if s ≤ t then p (π t) * w (π s) else 0) =
        ∑ a : Fin m, ∑ b : Fin m, if π.symm b ≤ π.symm a then p a * w b else 0 := by
      rw [← Equiv.sum_comp π (fun a => ∑ b : Fin m, if π.symm b ≤ π.symm a then p a * w b else 0)]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Equiv.sum_comp π (fun b => if π.symm b ≤ π.symm (π t) then p (π t) * w b else 0)]
      apply Finset.sum_congr rfl
      intro s _
      simp
    rw [h2]
    -- Split into diagonal (a = b), strict upper (a < b), and strict lower (b < a)
    have hsplit :
        (∑ a : Fin m, ∑ b : Fin m, if π.symm b ≤ π.symm a then p a * w b else 0) =
        (∑ a : Fin m, p a * w a) +
        (∑ a : Fin m, ∑ b : Fin m, if a < b then (if π.symm b < π.symm a then p a * w b else 0) else 0) +
        (∑ a : Fin m, ∑ b : Fin m, if b < a then (if π.symm b < π.symm a then p a * w b else 0) else 0) := by
      have htri : ∀ a b : Fin m,
          (if π.symm b ≤ π.symm a then p a * w b else 0) =
          (if a = b then p a * w b else 0) +
          (if a < b then (if π.symm b < π.symm a then p a * w b else 0) else 0) +
          (if b < a then (if π.symm b < π.symm a then p a * w b else 0) else 0) := by
        intro a b
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · have hne : a ≠ b := ne_of_lt hlt
          have hnotgt : ¬ (b < a) := not_lt.mpr (le_of_lt hlt)
          have hsym_ne : π.symm b ≠ π.symm a := fun h => hne (π.symm.injective h).symm
          have hiff : π.symm b ≤ π.symm a ↔ π.symm b < π.symm a :=
            ⟨fun h => lt_of_le_of_ne h hsym_ne, le_of_lt⟩
          simp [hlt, hne, hnotgt, hiff]
        · simp
        · have hne : a ≠ b := ne_of_gt hgt
          have hnotlt : ¬ (a < b) := not_lt.mpr (le_of_lt hgt)
          have hsym_ne : π.symm b ≠ π.symm a := fun h => hne (π.symm.injective h).symm
          have hiff : π.symm b ≤ π.symm a ↔ π.symm b < π.symm a :=
            ⟨fun h => lt_of_le_of_ne h hsym_ne, le_of_lt⟩
          simp [hgt, hne, hnotlt, hiff]
      simp_rw [htri, Finset.sum_add_distrib]
      congr 2
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba.symm]
      · intro hnot; exact absurd (Finset.mem_univ a) hnot
    rw [hsplit]
    -- Swap summation variables in the third term so both off-diagonal sums are over i < j
    have hswap :
        (∑ a : Fin m, ∑ b : Fin m, if b < a then (if π.symm b < π.symm a then p a * w b else 0) else 0) =
        ∑ i : Fin m, ∑ j : Fin m, if i < j then (if π.symm i < π.symm j then p j * w i else 0) else 0 := by
      rw [Finset.sum_comm]
    rw [hswap, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have hne : π.symm i ≠ π.symm j := fun h => (ne_of_lt hij) (π.symm.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hnot : ¬ (π.symm j < π.symm i) := not_lt.mpr (le_of_lt hlt)
        simp [hlt, hnot]
      · have hnot : ¬ (π.symm i < π.symm j) := not_lt.mpr (le_of_lt hgt)
        simp [hgt, hnot]
    · simp [hij]
  rw [hmain]
  ring

/-- Predicate: permutation `π₀` orders atoms in decreasing mass-per-unit-cost ratio `p_i / w_i`. -/
def isRatioAntitone {m : ℕ} (p w : Fin m → ℚ) (π₀ : Equiv.Perm (Fin m)) : Prop :=
  ∀ t₁ t₂ : Fin m, t₁ ≤ t₂ → p (π₀ t₂) / w (π₀ t₂) ≤ p (π₀ t₁) / w (π₀ t₁)

/-- Exact closed-form pairwise-inversion regret comparing ANY permutation `π` to ANY
    `p_i / w_i`-antitone permutation `π₀`:
    `W(π) - W(π₀) = ∑_{t₁ < t₂, π⁻¹(π₀ t₂) < π⁻¹(π₀ t₁)} (p(π₀ t₁)*w(π₀ t₂) - p(π₀ t₂)*w(π₀ t₁))`. -/
theorem weightedExpectedWork_regret_eq {m : ℕ} (p w : Fin m → ℚ)
    (π π₀ : Equiv.Perm (Fin m)) (C : ℚ) :
    weightedExpectedWork p w π C - weightedExpectedWork p w π₀ C =
      ∑ t₁ : Fin m, ∑ t₂ : Fin m,
        if t₁ < t₂ then
          (if π.symm (π₀ t₂) < π.symm (π₀ t₁) then
            p (π₀ t₁) * w (π₀ t₂) - p (π₀ t₂) * w (π₀ t₁)
          else 0)
        else 0 := by
  -- Express pairwise sum in coordinates of π₀ instead of raw Fin m order
  have hreidx : ∀ σ : Equiv.Perm (Fin m),
      (∑ i : Fin m, ∑ j : Fin m,
        if i < j then (if σ.symm i < σ.symm j then p j * w i else p i * w j) else 0) =
      ∑ t₁ : Fin m, ∑ t₂ : Fin m,
        if t₁ < t₂ then
          (if σ.symm (π₀ t₁) < σ.symm (π₀ t₂) then p (π₀ t₂) * w (π₀ t₁) else p (π₀ t₁) * w (π₀ t₂))
        else 0 := by
    intro σ
    -- Both sides equal (1/2) * ∑_{a ≠ b} (if σ⁻¹ a < σ⁻¹ b then p b * w a else p a * w b)
    have hsym_raw :
        2 * (∑ i : Fin m, ∑ j : Fin m,
          if i < j then (if σ.symm i < σ.symm j then p j * w i else p i * w j) else 0) =
        ∑ i : Fin m, ∑ j : Fin m,
          if i ≠ j then (if σ.symm i < σ.symm j then p j * w i else p i * w j) else 0 := by
      have hcomm :
          (∑ i : Fin m, ∑ j : Fin m,
            if j < i then (if σ.symm i < σ.symm j then p j * w i else p i * w j) else 0) =
          ∑ i : Fin m, ∑ j : Fin m,
            if i < j then (if σ.symm i < σ.symm j then p j * w i else p i * w j) else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i < j
        · simp only [hij, ↓reduceIte]
          have hne : σ.symm i ≠ σ.symm j := fun h => (ne_of_lt hij) (σ.symm.injective h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hnot : ¬ (σ.symm j < σ.symm i) := not_lt.mpr (le_of_lt hlt)
            simp [hlt, hnot]
          · have hnot : ¬ (σ.symm i < σ.symm j) := not_lt.mpr (le_of_lt hgt)
            simp [hgt, hnot]
        · simp [hij]
      have hadd :
          (∑ i : Fin m, ∑ j : Fin m,
            if i ≠ j then (if σ.symm i < σ.symm j then p j * w i else p i * w j) else 0) =
          (∑ i : Fin m, ∑ j : Fin m,
            if i < j then (if σ.symm i < σ.symm j then p j * w i else p i * w j) else 0) +
          (∑ i : Fin m, ∑ j : Fin m,
            if j < i then (if σ.symm i < σ.symm j then p j * w i else p i * w j) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have hne : i ≠ j := ne_of_lt hlt
          have hnot : ¬ (j < i) := not_lt.mpr (le_of_lt hlt)
          simp [hlt, hne, hnot]
        · simp
        · have hne : i ≠ j := ne_of_gt hgt
          have hnot : ¬ (i < j) := not_lt.mpr (le_of_lt hgt)
          simp [hgt, hne, hnot]
      rw [hadd, hcomm]; ring
    have hsym_perm :
        2 * (∑ t₁ : Fin m, ∑ t₂ : Fin m,
          if t₁ < t₂ then
            (if σ.symm (π₀ t₁) < σ.symm (π₀ t₂) then p (π₀ t₂) * w (π₀ t₁) else p (π₀ t₁) * w (π₀ t₂))
          else 0) =
        ∑ t₁ : Fin m, ∑ t₂ : Fin m,
          if t₁ ≠ t₂ then
            (if σ.symm (π₀ t₁) < σ.symm (π₀ t₂) then p (π₀ t₂) * w (π₀ t₁) else p (π₀ t₁) * w (π₀ t₂))
          else 0 := by
      have hcomm :
          (∑ t₁ : Fin m, ∑ t₂ : Fin m,
            if t₂ < t₁ then
              (if σ.symm (π₀ t₁) < σ.symm (π₀ t₂) then p (π₀ t₂) * w (π₀ t₁) else p (π₀ t₁) * w (π₀ t₂))
            else 0) =
          ∑ t₁ : Fin m, ∑ t₂ : Fin m,
            if t₁ < t₂ then
              (if σ.symm (π₀ t₁) < σ.symm (π₀ t₂) then p (π₀ t₂) * w (π₀ t₁) else p (π₀ t₁) * w (π₀ t₂))
            else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t₁ _
        apply Finset.sum_congr rfl
        intro t₂ _
        by_cases hlt : t₁ < t₂
        · simp only [hlt, ↓reduceIte]
          have hne : σ.symm (π₀ t₁) ≠ σ.symm (π₀ t₂) :=
            fun h => (ne_of_lt hlt) (π₀.injective (σ.symm.injective h))
          rcases lt_or_gt_of_ne hne with h1 | h2
          · have hnot : ¬ (σ.symm (π₀ t₂) < σ.symm (π₀ t₁)) := not_lt.mpr (le_of_lt h1)
            simp [h1, hnot]
          · have hnot : ¬ (σ.symm (π₀ t₁) < σ.symm (π₀ t₂)) := not_lt.mpr (le_of_lt h2)
            simp [h2, hnot]
        · simp [hlt]
      have hadd :
          (∑ t₁ : Fin m, ∑ t₂ : Fin m,
            if t₁ ≠ t₂ then
              (if σ.symm (π₀ t₁) < σ.symm (π₀ t₂) then p (π₀ t₂) * w (π₀ t₁) else p (π₀ t₁) * w (π₀ t₂))
            else 0) =
          (∑ t₁ : Fin m, ∑ t₂ : Fin m,
            if t₁ < t₂ then
              (if σ.symm (π₀ t₁) < σ.symm (π₀ t₂) then p (π₀ t₂) * w (π₀ t₁) else p (π₀ t₁) * w (π₀ t₂))
            else 0) +
          (∑ t₁ : Fin m, ∑ t₂ : Fin m,
            if t₂ < t₁ then
              (if σ.symm (π₀ t₁) < σ.symm (π₀ t₂) then p (π₀ t₂) * w (π₀ t₁) else p (π₀ t₁) * w (π₀ t₂))
            else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t₁ _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t₂ _
        rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
        · have hne : t₁ ≠ t₂ := ne_of_lt hlt
          have hnot : ¬ (t₂ < t₁) := not_lt.mpr (le_of_lt hlt)
          simp [hlt, hne, hnot]
        · simp
        · have hne : t₁ ≠ t₂ := ne_of_gt hgt
          have hnot : ¬ (t₁ < t₂) := not_lt.mpr (le_of_lt hgt)
          simp [hgt, hne, hnot]
      rw [hadd, hcomm]; ring
    have heq_double :
        (∑ i : Fin m, ∑ j : Fin m,
          if i ≠ j then (if σ.symm i < σ.symm j then p j * w i else p i * w j) else 0) =
        ∑ t₁ : Fin m, ∑ t₂ : Fin m,
          if t₁ ≠ t₂ then
            (if σ.symm (π₀ t₁) < σ.symm (π₀ t₂) then p (π₀ t₂) * w (π₀ t₁) else p (π₀ t₁) * w (π₀ t₂))
          else 0 := by
      rw [← Equiv.sum_comp π₀ (fun i => ∑ j : Fin m,
        if i ≠ j then (if σ.symm i < σ.symm j then p j * w i else p i * w j) else 0)]
      apply Finset.sum_congr rfl
      intro t₁ _
      rw [← Equiv.sum_comp π₀ (fun j =>
        if π₀ t₁ ≠ j then (if σ.symm (π₀ t₁) < σ.symm j then p j * w (π₀ t₁) else p (π₀ t₁) * w j) else 0)]
      apply Finset.sum_congr rfl
      intro t₂ _
      have hne_iff : π₀ t₁ ≠ π₀ t₂ ↔ t₁ ≠ t₂ := not_congr π₀.injective.eq_iff
      simp [hne_iff]
    linarith
  rw [weightedExpectedWork_eq_pairwise p w π C, weightedExpectedWork_eq_pairwise p w π₀ C,
    hreidx π, hreidx π₀]
  have hsub :
      (∑ t₁ : Fin m, ∑ t₂ : Fin m,
        if t₁ < t₂ then
          (if π.symm (π₀ t₁) < π.symm (π₀ t₂) then p (π₀ t₂) * w (π₀ t₁) else p (π₀ t₁) * w (π₀ t₂))
        else 0) -
      (∑ t₁ : Fin m, ∑ t₂ : Fin m,
        if t₁ < t₂ then
          (if π₀.symm (π₀ t₁) < π₀.symm (π₀ t₂) then p (π₀ t₂) * w (π₀ t₁) else p (π₀ t₁) * w (π₀ t₂))
        else 0) =
      ∑ t₁ : Fin m, ∑ t₂ : Fin m,
        if t₁ < t₂ then
          (if π.symm (π₀ t₂) < π.symm (π₀ t₁) then
            p (π₀ t₁) * w (π₀ t₂) - p (π₀ t₂) * w (π₀ t₁)
          else 0)
        else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t₁ _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t₂ _
    by_cases hlt : t₁ < t₂
    · simp only [hlt, ↓reduceIte, Equiv.symm_apply_apply]
      have hne : π.symm (π₀ t₁) ≠ π.symm (π₀ t₂) :=
        fun h => (ne_of_lt hlt) (π₀.injective (π.symm.injective h))
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have hnot : ¬ (π.symm (π₀ t₂) < π.symm (π₀ t₁)) := not_lt.mpr (le_of_lt h1)
        simp [h1, hnot]
      · have hnot : ¬ (π.symm (π₀ t₁) < π.symm (π₀ t₂)) := not_lt.mpr (le_of_lt h2)
        simp [h2, hnot]
    · simp [hlt]
  linarith

/-- Exact adjacent-swap identity: swapping the atoms at adjacent positions `a` and `b`
    (`b.val = a.val + 1`) via `π * Equiv.swap a b` changes `weightedExpectedWork` by
    EXACTLY `p (π a) * w (π b) - p (π b) * w (π a)`. -/
theorem adjacent_swap_diff_exact {m : ℕ} (p w : Fin m → ℚ) (π : Equiv.Perm (Fin m)) (C : ℚ)
    (a b : Fin m) (hab : b.val = a.val + 1) :
    weightedExpectedWork p w (π * Equiv.swap a b) C - weightedExpectedWork p w π C =
      p (π a) * w (π b) - p (π b) * w (π a) := by
  rw [weightedExpectedWork_regret_eq p w (π * Equiv.swap a b) π C]
  have hsymm : ∀ t : Fin m, (π * Equiv.swap a b).symm (π t) = Equiv.swap a b t := by
    intro t
    have hinv : (π * Equiv.swap a b).symm = Equiv.swap a b * π.symm := by
      ext x; simp [Equiv.Perm.mul_def]
    rw [hinv, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
  simp_rw [hsymm]
  have hab_lt : a < b := Fin.lt_def.mpr (by omega)
  have honly : ∀ t₁ t₂ : Fin m,
      (t₁ < t₂ ∧ Equiv.swap a b t₂ < Equiv.swap a b t₁) ↔ (t₁ = a ∧ t₂ = b) := by
    intro t₁ t₂
    constructor
    · rintro ⟨h12, hsw⟩
      by_cases h1a : t₁ = a
      · by_cases h2b : t₂ = b
        · exact ⟨h1a, h2b⟩
        · have h2a : t₂ ≠ a := fun h => ne_of_lt h12 (h1a.trans h.symm)
          rw [h1a, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2a h2b] at hsw
          have h12v : a.val < t₂.val := by rw [← h1a]; exact Fin.lt_def.mp h12
          have hswv : t₂.val < b.val := Fin.lt_def.mp hsw
          omega
      · by_cases h1b : t₁ = b
        · have h2a : t₂ ≠ a := fun h => by
            have hv := Fin.lt_def.mp h12; rw [h1b, h] at hv; omega
          have h2b : t₂ ≠ b := fun h => ne_of_lt h12 (h1b.trans h.symm)
          rw [h1b, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h2a h2b] at hsw
          have h12v : b.val < t₂.val := by rw [← h1b]; exact Fin.lt_def.mp h12
          have hswv : t₂.val < a.val := Fin.lt_def.mp hsw
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1a h1b] at hsw
          by_cases h2a : t₂ = a
          · rw [h2a, Equiv.swap_apply_left] at hsw
            have h12v : t₁.val < a.val := by rw [← h2a]; exact Fin.lt_def.mp h12
            have hswv : b.val < t₁.val := Fin.lt_def.mp hsw
            omega
          · by_cases h2b : t₂ = b
            · rw [h2b, Equiv.swap_apply_right] at hsw
              have h12v : t₁.val < b.val := by rw [← h2b]; exact Fin.lt_def.mp h12
              have hswv : a.val < t₁.val := Fin.lt_def.mp hsw
              have h1av : t₁.val ≠ a.val := fun h => h1a (Fin.ext h)
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne h2a h2b] at hsw
              exact absurd hsw (not_lt.mpr (le_of_lt h12))
    · rintro ⟨rfl, rfl⟩
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      exact ⟨hab_lt, hab_lt⟩
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · have hsw : Equiv.swap a b b < Equiv.swap a b a := by
        rw [Equiv.swap_apply_right, Equiv.swap_apply_left]; exact hab_lt
      simp only [hab_lt, hsw, ↓reduceIte]
    · intro t₂ _ h2b
      by_cases h1 : a < t₂
      · have hnot : ¬ (Equiv.swap a b t₂ < Equiv.swap a b a) := fun h =>
          h2b ((honly a t₂).mp ⟨h1, h⟩).2
        simp only [h1, hnot, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · intro t₁ _ h1a
    apply Finset.sum_eq_zero
    intro t₂ _
    by_cases h1 : t₁ < t₂
    · have hnot : ¬ (Equiv.swap a b t₂ < Equiv.swap a b t₁) := fun h =>
        h1a ((honly t₁ t₂).mp ⟨h1, h⟩).1
      simp only [h1, hnot, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Global optimality of decreasing `p_i / w_i` order (Smith's Rule) over ALL `m!` permutations:
    for positive costs `w i > 0`, any `π₀` with decreasing `p_i / w_i` minimizes
    `weightedExpectedWork p w π C` across every permutation `π : Equiv.Perm (Fin m)`. -/
theorem weightedExpectedWork_optimal_of_ratio_antitone {m : ℕ} (p w : Fin m → ℚ)
    (hw : ∀ i : Fin m, 0 < w i) (π₀ : Equiv.Perm (Fin m))
    (hanti : isRatioAntitone p w π₀) (C : ℚ) (π : Equiv.Perm (Fin m)) :
    weightedExpectedWork p w π₀ C ≤ weightedExpectedWork p w π C := by
  have hreg := weightedExpectedWork_regret_eq p w π π₀ C
  have hnonneg :
      0 ≤ ∑ t₁ : Fin m, ∑ t₂ : Fin m,
        if t₁ < t₂ then
          (if π.symm (π₀ t₂) < π.symm (π₀ t₁) then
            p (π₀ t₁) * w (π₀ t₂) - p (π₀ t₂) * w (π₀ t₁)
          else 0)
        else 0 := by
    apply Finset.sum_nonneg
    intro t₁ _
    apply Finset.sum_nonneg
    intro t₂ _
    split_ifs with hlt _
    · have hrat := hanti t₁ t₂ (le_of_lt hlt)
      have hw1 : 0 < w (π₀ t₁) := hw (π₀ t₁)
      have hw2 : 0 < w (π₀ t₂) := hw (π₀ t₂)
      have hcross : p (π₀ t₂) * w (π₀ t₁) ≤ p (π₀ t₁) * w (π₀ t₂) := by
        exact (div_le_div_iff₀ hw2 hw1).mp hrat
      linarith
    · exact le_rfl
    · exact le_rfl
  linarith

/-- Existence of a globally optimal `p_i / w_i`-antitone permutation `π₀ : Equiv.Perm (Fin m)`. -/
theorem exists_optimal_ratio_antitone_perm {m : ℕ} (p w : Fin m → ℚ)
    (hw : ∀ i : Fin m, 0 < w i) :
    ∃ π₀ : Equiv.Perm (Fin m), isRatioAntitone p w π₀ ∧
      ∀ (C : ℚ) (π : Equiv.Perm (Fin m)),
        weightedExpectedWork p w π₀ C ≤ weightedExpectedWork p w π C := by
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin m))).Nonempty :=
    ⟨Equiv.refl (Fin m), Finset.mem_univ _⟩
  obtain ⟨π₀, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun π : Equiv.Perm (Fin m) => weightedExpectedWork p w π 0) hne
  have hadj : ∀ a b : Fin m, b.val = a.val + 1 →
      p (π₀ b) / w (π₀ b) ≤ p (π₀ a) / w (π₀ a) := by
    intro a b hab
    have hle : weightedExpectedWork p w π₀ 0 ≤ weightedExpectedWork p w (π₀ * Equiv.swap a b) 0 :=
      hmin (π₀ * Equiv.swap a b) (Finset.mem_univ _)
    have hdiff := adjacent_swap_diff_exact p w π₀ 0 a b hab
    have hcross : p (π₀ b) * w (π₀ a) ≤ p (π₀ a) * w (π₀ b) := by linarith
    exact (div_le_div_iff₀ (hw (π₀ b)) (hw (π₀ a))).mpr hcross
  have hanti : isRatioAntitone p w π₀ := by
    intro t₁ t₂ hle
    have hstep : ∀ d : ℕ, ∀ x y : Fin m, y.val = x.val + d →
        p (π₀ y) / w (π₀ y) ≤ p (π₀ x) / w (π₀ x) := by
      intro d
      induction d with
      | zero =>
        intro x y hxy
        have : y = x := Fin.ext (by omega)
        subst this; exact le_rfl
      | succ d ih =>
        intro x y hxy
        let z : Fin m := ⟨x.val + d, by omega⟩
        have h1 : p (π₀ y) / w (π₀ y) ≤ p (π₀ z) / w (π₀ z) := hadj z y (by simp [z]; omega)
        have h2 : p (π₀ z) / w (π₀ z) ≤ p (π₀ x) / w (π₀ x) := ih x z (by simp [z])
        exact le_trans h1 h2
    exact hstep (t₂.val - t₁.val) t₁ t₂ (by have := Fin.le_def.mp hle; omega)
  exact ⟨π₀, hanti, fun C π => weightedExpectedWork_optimal_of_ratio_antitone p w hw π₀ hanti C π⟩

-- ============================================================================
-- Section 3: Exact Unit-Cost Specialization Recovering `T-2394`
-- ============================================================================

/-- Unit-cost prefix cost equals `t.val + 1`. -/
theorem unit_cost_prefixCost {m : ℕ} (π : Equiv.Perm (Fin m)) (t : Fin m) :
    prefixCost (fun _ => (1 : ℚ)) π t = (t.val : ℚ) + 1 := by
  unfold prefixCost
  have hcard : ((Finset.univ : Finset (Fin m)).filter (fun j => j ≤ t)).card = t.val + 1 := by
    have hbij : ((Finset.univ : Finset (Fin m)).filter (fun j => j ≤ t)).card =
        (Finset.range (t.val + 1)).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp hj))
      · intro j₁ _ j₂ _ heq; exact Fin.ext heq
      · intro k hk
        have hlt : k < t.val + 1 := Finset.mem_range.mp hk
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.le_def.mpr (by dsimp only; omega)
    rw [hbij, Finset.card_range]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  push_cast
  rfl

/-- Exact unit-cost recovery of the `T-2394` expected-work formula:
    setting `w = fun _ => 1` in `weightedExpectedWork` gives
    `∑ t, (t.val + 1) * p (π t) + tailMass p * (m + C)`. -/
theorem unit_cost_weightedExpectedWork_eq {m : ℕ} (p : Fin m → ℚ)
    (π : Equiv.Perm (Fin m)) (C : ℚ) :
    weightedExpectedWork p (fun _ => (1 : ℚ)) π C =
      (∑ t : Fin m, ((t.val : ℚ) + 1) * p (π t)) + tailMass p * ((m : ℚ) + C) := by
  unfold weightedExpectedWork
  have hsum1 : (∑ j : Fin m, (1 : ℚ)) = (m : ℚ) := by simp
  rw [hsum1]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [unit_cost_prefixCost, mul_comm]

/-- Exact unit-cost recovery of the `T-2394` descending-mass optimality theorem:
    at `w = fun _ => 1`, any permutation `π₀` with `Antitone (p ∘ π₀)` minimizes expected work
    across all `m!` permutations. -/
theorem unit_cost_descending_mass_optimal {m : ℕ} (p : Fin m → ℚ)
    (π₀ : Equiv.Perm (Fin m)) (hanti : Antitone (fun t => p (π₀ t)))
    (C : ℚ) (π : Equiv.Perm (Fin m)) :
    (∑ t : Fin m, ((t.val : ℚ) + 1) * p (π₀ t)) + tailMass p * ((m : ℚ) + C) ≤
      (∑ t : Fin m, ((t.val : ℚ) + 1) * p (π t)) + tailMass p * ((m : ℚ) + C) := by
  rw [← unit_cost_weightedExpectedWork_eq p π₀ C, ← unit_cost_weightedExpectedWork_eq p π C]
  apply weightedExpectedWork_optimal_of_ratio_antitone p (fun _ => 1) (fun _ => by norm_num) π₀
  intro t₁ t₂ hle
  simpa using hanti hle

/-- Concrete disjoint-atom benchmark check (`m = 3, p = (3/10, 3/10, 3/10), w = (1, 1, 1), C = 10`):
    exact disjoint-atom expected work is `31/10 = 3.10` (with residual tail mass `1/10`). -/
theorem weightedExpectedWork_example_m3 :
    weightedExpectedWork (m := 3) (fun _ => (3 : ℚ) / 10) (fun _ => (1 : ℚ))
      (Equiv.refl (Fin 3)) 10 = (31 : ℚ) / 10 := by
  rw [unit_cost_weightedExpectedWork_eq]
  unfold tailMass
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num

-- ============================================================================
-- Section 4: Finite Path-Mixture & Inductive Adaptive Decision-Tree Lower Bounds
-- ============================================================================

/-- Finite path-mixture lower bound for adaptive/randomized checking policies:
    for ANY finite sample space `Ω`, nonnegative weights `μ : Ω → ℚ` with `∑ ω, μ ω = 1`,
    and ANY family of checking orders `paths : Ω → Equiv.Perm (Fin m)`, the mixture expected
    work cannot beat the deterministic `p_i / w_i`-sorted order `π₀`. -/
theorem adaptive_path_mixture_lower_bound {m : ℕ} {Ω : Type*} [Fintype Ω]
    (p w : Fin m → ℚ) (hw : ∀ i : Fin m, 0 < w i)
    (π₀ : Equiv.Perm (Fin m)) (hanti : isRatioAntitone p w π₀) (C : ℚ)
    (μ : Ω → ℚ) (hμ_nonneg : ∀ ω, 0 ≤ μ ω) (hμ_sum : ∑ ω : Ω, μ ω = 1)
    (paths : Ω → Equiv.Perm (Fin m)) :
    weightedExpectedWork p w π₀ C ≤
      ∑ ω : Ω, μ ω * weightedExpectedWork p w (paths ω) C := by
  calc
    weightedExpectedWork p w π₀ C
      = (∑ ω : Ω, μ ω) * weightedExpectedWork p w π₀ C := by rw [hμ_sum, one_mul]
    _ = ∑ ω : Ω, μ ω * weightedExpectedWork p w π₀ C := by rw [Finset.sum_mul]
    _ ≤ ∑ ω : Ω, μ ω * weightedExpectedWork p w (paths ω) C := by
          apply Finset.sum_le_sum
          intro ω _
          exact mul_le_mul_of_nonneg_left
            (weightedExpectedWork_optimal_of_ratio_antitone p w hw π₀ hanti C (paths ω))
            (hμ_nonneg ω)

/-- Explicit inductive adaptive atom-checking policy tree:
    at each node, either abort atom checking and invoke the residual solver (`fallback`),
    or test atom `a : Fin m` (stopping on hit, continuing to `onMiss` on miss). -/
inductive AdaptivePolicy (m : ℕ) where
  | fallback : AdaptivePolicy m
  | check (a : Fin m) (onMiss : AdaptivePolicy m) : AdaptivePolicy m

/-- Exact expected work of an adaptive policy starting with already-failed atom set `S`. -/
def policyWork {m : ℕ} (p w : Fin m → ℚ) (C : ℚ) :
    Finset (Fin m) → AdaptivePolicy m → ℚ
  | S, .fallback => (1 - ∑ i ∈ S, p i) * C
  | S, .check a onMiss => (1 - ∑ i ∈ S, p i) * w a + policyWork p w C (insert a S) onMiss

/-- Build the complete adaptive checking policy executing permutation `π` from position `k` onward. -/
def policyOfPermAux {m : ℕ} (π : Equiv.Perm (Fin m)) : ℕ → AdaptivePolicy m
  | 0 => .fallback
  | k + 1 =>
    if h : m - (k + 1) < m then
      .check (π ⟨m - (k + 1), h⟩) (policyOfPermAux π k)
    else
      .fallback

/-- Complete adaptive checking policy corresponding to a fixed permutation `π`. -/
def policyOfPerm {m : ℕ} (π : Equiv.Perm (Fin m)) : AdaptivePolicy m :=
  policyOfPermAux π m

/-- Exact agreement between `policyWork` of `policyOfPerm π` and `weightedExpectedWork p w π C`. -/
theorem policyWork_ofPerm_eq {m : ℕ} (p w : Fin m → ℚ) (π : Equiv.Perm (Fin m)) (C : ℚ) :
    policyWork p w C ∅ (policyOfPerm π) = weightedExpectedWork p w π C := by
  rw [weightedExpectedWork_eq_survival_form]
  unfold policyOfPerm survivalExpectedWork tailMass
  -- Generalize over remaining suffix length k ≤ m with prefix set S_k = {π j | j.val < m - k}
  suffices hgen : ∀ k : ℕ, k ≤ m →
      policyWork p w C
        ((Finset.univ : Finset (Fin m)).filter (fun i => (π.symm i).val < m - k))
        (policyOfPermAux π k) =
      (∑ t : Fin m, if m - k ≤ t.val then
          w (π t) * (1 - ∑ j : Fin m, if j < t then p (π j) else 0)
        else 0) +
      (1 - ∑ i : Fin m, p i) * C by
    have h0 := hgen m le_rfl
    have hS0 : ((Finset.univ : Finset (Fin m)).filter (fun i => (π.symm i).val < m - m)) = ∅ := by
      ext i; simp
    rw [hS0] at h0
    rw [h0]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    simp
  intro k
  induction k with
  | zero =>
    intro _
    have hSfull : ((Finset.univ : Finset (Fin m)).filter (fun i => (π.symm i).val < m - 0)) =
        Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero, iff_true]
      exact (π.symm i).2
    simp only [policyOfPermAux, policyWork]
    rw [hSfull]
    have hsum0 : (∑ t : Fin m, if m - 0 ≤ t.val then
        w (π t) * (1 - ∑ j : Fin m, if j < t then p (π j) else 0) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have hlt : ¬ (m - 0 ≤ t.val) := by have := t.2; omega
      simp only [hlt, ↓reduceIte]
    rw [hsum0, zero_add]
  | succ k ih =>
    intro hkm
    have hlt : m - (k + 1) < m := by omega
    let t0 : Fin m := ⟨m - (k + 1), hlt⟩
    simp only [policyOfPermAux, hlt, ↓reduceDIte, policyWork]
    have hS_next :
        insert (π t0) ((Finset.univ : Finset (Fin m)).filter (fun i => (π.symm i).val < m - (k + 1))) =
        (Finset.univ : Finset (Fin m)).filter (fun i => (π.symm i).val < m - k) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | hi)
        · simp only [Equiv.symm_apply_apply, t0]; omega
        · omega
      · intro hi
        by_cases heq : (π.symm i).val = m - (k + 1)
        · left
          have hfin : π.symm i = t0 := Fin.ext heq
          rw [← hfin, Equiv.apply_symm_apply]
        · right; omega
    have hsum_pref :
        (∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => (π.symm i).val < m - (k + 1)), p i) =
        ∑ j : Fin m, if j < t0 then p (π j) else 0 := by
      rw [Finset.sum_filter]
      rw [← Equiv.sum_comp π (fun i => if (π.symm i).val < m - (k + 1) then p i else 0)]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Equiv.symm_apply_apply, t0, Fin.lt_def]
    rw [hS_next, ih (by omega), hsum_pref]
    have hsplit :
        (∑ t : Fin m, if m - (k + 1) ≤ t.val then
          w (π t) * (1 - ∑ j : Fin m, if j < t then p (π j) else 0) else 0) =
        w (π t0) * (1 - ∑ j : Fin m, if j < t0 then p (π j) else 0) +
        ∑ t : Fin m, if m - k ≤ t.val then
          w (π t) * (1 - ∑ j : Fin m, if j < t then p (π j) else 0) else 0 := by
      have hstep :
          (∑ t : Fin m, if m - (k + 1) ≤ t.val then
            w (π t) * (1 - ∑ j : Fin m, if j < t then p (π j) else 0) else 0) -
          (∑ t : Fin m, if m - k ≤ t.val then
            w (π t) * (1 - ∑ j : Fin m, if j < t then p (π j) else 0) else 0) =
          w (π t0) * (1 - ∑ j : Fin m, if j < t0 then p (π j) else 0) := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single t0]
        · have h1 : m - (k + 1) ≤ t0.val := by simp [t0]
          have h2 : ¬ (m - k ≤ t0.val) := by simp [t0]; omega
          simp [h1, h2]
        · intro t _ hne
          have hval_ne : t.val ≠ m - (k + 1) := fun h => hne (Fin.ext h)
          have hiff : m - (k + 1) ≤ t.val ↔ m - k ≤ t.val := by omega
          simp [hiff]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      linarith
    rw [hsplit]
    ring

/-- Unconditional residual tail floor for EVERY adaptive decision-tree policy (including early
    aborts, partial checking, or redundant re-checks): `tailMass p * C ≤ policyWork p w C S pol`. -/
theorem policyWork_tail_floor {m : ℕ} (p w : Fin m → ℚ)
    (hp : ∀ i : Fin m, 0 ≤ p i) (hpsum : ∑ i : Fin m, p i ≤ 1)
    (hw : ∀ i : Fin m, 0 < w i) (C : ℚ) (hC : 0 ≤ C) :
    ∀ (pol : AdaptivePolicy m) (S : Finset (Fin m)),
      tailMass p * C ≤ policyWork p w C S pol := by
  intro pol
  induction pol with
  | fallback =>
    intro S
    unfold policyWork tailMass
    have hsub : ∑ i ∈ S, p i ≤ ∑ i : Fin m, p i :=
      Finset.sum_le_univ_sum_of_nonneg hp
    have hrem : 1 - ∑ i : Fin m, p i ≤ 1 - ∑ i ∈ S, p i := by linarith
    exact mul_le_mul_of_nonneg_right hrem hC
  | check a onMiss ih =>
    intro S
    unfold policyWork
    have hsub : ∑ i ∈ S, p i ≤ ∑ i : Fin m, p i :=
      Finset.sum_le_univ_sum_of_nonneg hp
    have hrem0 : 0 ≤ 1 - ∑ i ∈ S, p i := by linarith
    have hstep0 : 0 ≤ (1 - ∑ i ∈ S, p i) * w a := mul_nonneg hrem0 (le_of_lt (hw a))
    have hrec := ih (insert a S)
    linarith

/-- Finite mixture of arbitrary adaptive decision trees still respects the unconditional
    residual tail floor `tailMass p * C`. -/
theorem adaptive_tree_mixture_tail_floor {m : ℕ} {Ω : Type*} [Fintype Ω]
    (p w : Fin m → ℚ) (hp : ∀ i : Fin m, 0 ≤ p i) (hpsum : ∑ i : Fin m, p i ≤ 1)
    (hw : ∀ i : Fin m, 0 < w i) (C : ℚ) (hC : 0 ≤ C)
    (μ : Ω → ℚ) (hμ_nonneg : ∀ ω, 0 ≤ μ ω) (hμ_sum : ∑ ω : Ω, μ ω = 1)
    (policies : Ω → AdaptivePolicy m) :
    tailMass p * C ≤ ∑ ω : Ω, μ ω * policyWork p w C ∅ (policies ω) := by
  calc
    tailMass p * C
      = (∑ ω : Ω, μ ω) * (tailMass p * C) := by rw [hμ_sum, one_mul]
    _ = ∑ ω : Ω, μ ω * (tailMass p * C) := by rw [Finset.sum_mul]
    _ ≤ ∑ ω : Ω, μ ω * policyWork p w C ∅ (policies ω) := by
          apply Finset.sum_le_sum
          intro ω _
          exact mul_le_mul_of_nonneg_left
            (policyWork_tail_floor p w hp hpsum hw C hC (policies ω) ∅)
            (hμ_nonneg ω)

/-- Exact threshold characterizing when checking an unchecked atom `a ∉ S` before fallback
    beats immediate fallback: `policyWork(check a fallback) ≤ policyWork(fallback)` iff
    `(1 - ∑_{i ∈ S} p_i) * w a ≤ p a * C`. -/
theorem check_vs_fallback_threshold {m : ℕ} (p w : Fin m → ℚ) (C : ℚ)
    (S : Finset (Fin m)) (a : Fin m) (ha : a ∉ S) :
    policyWork p w C S (.check a .fallback) ≤ policyWork p w C S .fallback ↔
      (1 - ∑ i ∈ S, p i) * w a ≤ p a * C := by
  simp only [policyWork]
  rw [Finset.sum_insert ha]
  constructor <;> intro h <;> linarith

-- ============================================================================
-- Section 5: Finite Generic-Group Residual Square-Root Barrier `Ω(√(r - m))`
-- ============================================================================

/-- A `T`-query non-adaptive generic-group solver invoked on the residual set
    `Residual = Finset.univ \ Atoms` (`|Residual| = r - m`) after all `m` known atoms fail:
    produces `T + 2` affine-linear forms `a_i + b_i * X` and a fallback guess `guess : ZMod r`. -/
structure ResidualGGMAdv (r T : ℕ) where
  a : Fin (T + 2) → ZMod r
  b : Fin (T + 2) → ZMod r
  guess : ZMod r

/-- Non-trivial linear collision event revealing secret `x : ZMod r`. -/
def hasResidualCollision {r T : ℕ} (A : ResidualGGMAdv r T) (x : ZMod r) : Prop :=
  ∃ i j : Fin (T + 2), i < j ∧
    (A.a i ≠ A.a j ∨ A.b i ≠ A.b j) ∧
    A.a i + A.b i * x = A.a j + A.b j * x

/-- Residual recovery event: either a non-trivial collision occurs or `x = A.guess`. -/
def residualRecovered {r T : ℕ} (A : ResidualGGMAdv r T) (x : ZMod r) : Prop :=
  x = A.guess ∨ hasResidualCollision A x

private theorem residual_pair_card_le_one {r : ℕ} [Fact r.Prime]
    (a1 b1 a2 b2 : ZMod r) (hne : a1 ≠ a2 ∨ b1 ≠ b2) :
    (Finset.univ.filter (fun x : ZMod r => a1 + b1 * x = a2 + b2 * x)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have hdiff : (b1 - b2) * (x - y) = 0 := by linear_combination hx - hy
  have hbne : b1 - b2 ≠ 0 := by
    intro hbeq
    have hb : b1 = b2 := sub_eq_zero.mp hbeq
    have ha : a1 = a2 := by linear_combination hx - hb * x
    rcases hne with h1 | h2
    · exact h1 ha
    · exact h2 hb
  rcases mul_eq_zero.mp hdiff with h0 | hxy
  · exact absurd h0 hbne
  · exact sub_eq_zero.mp hxy

private theorem card_fin_lt_pairs (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).card = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let S := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun p => p.1 < p.2)
    let S1 := S.filter (fun p => p.2.1 < n)
    let S2 := S.filter (fun p => ¬ p.2.1 < n)
    have hpart : S.card = S1.card + S2.card := by
      rw [← Finset.card_filter_add_card_filter_not (fun p : Fin (n + 1) × Fin (n + 1) => p.2.1 < n)]
    have hS1 : S1.card = ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).card := by
      refine Finset.card_bij
        (fun p hp => (⟨p.1.1, by
          simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact lt_trans hp.1 hp.2⟩,
          ⟨p.2.1, by
          simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hp.2⟩)) ?_ ?_ ?_
      · intro p hp
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.1
      · intro p1 _ p2 _ heq
        exact Prod.ext (Fin.ext (congrArg (fun q => q.1.1) heq)) (Fin.ext (congrArg (fun q => q.2.1) heq))
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(Fin.castSucc q.1, Fin.castSucc q.2), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
        exact ⟨hq, q.2.2⟩
    have hS2 : S2.card = n := by
      have hbij : S2.card = (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij
          (fun p hp => ⟨p.1.1, by
            simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have h2n : p.2.1 = n := by have := p.2.2; omega
            have h12 : p.1.1 < p.2.1 := hp.1
            omega⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p1 hp1 p2 hp2 heq
          simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          have h1 : p1.1.1 = p2.1.1 := congrArg (Fin.val : Fin n → ℕ) heq
          have h21 : p1.2.1 = n := by have := p1.2.2; omega
          have h22 : p2.2.1 = n := by have := p2.2.2; omega
          exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
        · intro i _
          refine ⟨(Fin.castSucc i, Fin.last n), ?_, Fin.ext rfl⟩
          simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
          exact ⟨i.2, by omega⟩
      rw [hbij, Finset.card_fin]
    have hsplit : S.card = ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).card + n := by
      rw [hpart, hS1, hS2]
    show S.card = (n + 1).choose 2
    rw [hsplit, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    ring

/-- Finite residual Shoup cardinality bound: any `T`-query generic-group solver recovers at most
    `1 + C(T + 2, 2)` secrets inside `Residual = Finset.univ \ Atoms`. -/
theorem residual_ggm_recovered_card_le {r T : ℕ} [Fact r.Prime]
    (Atoms : Finset (ZMod r)) (A : ResidualGGMAdv r T)
    [DecidablePred (residualRecovered A)] :
    ((Finset.univ \ Atoms).filter (residualRecovered A)).card ≤ 1 + (T + 2).choose 2 := by
  classical
  let P := (Finset.univ : Finset (Fin (T + 2) × Fin (T + 2))).filter (fun p => p.1 < p.2)
  let collSet : Fin (T + 2) × Fin (T + 2) → Finset (ZMod r) := fun p =>
    if A.a p.1 ≠ A.a p.2 ∨ A.b p.1 ≠ A.b p.2 then
      Finset.univ.filter (fun x : ZMod r => A.a p.1 + A.b p.1 * x = A.a p.2 + A.b p.2 * x)
    else ∅
  have hsub : (Finset.univ \ Atoms).filter (residualRecovered A) ⊆
      ({A.guess} : Finset (ZMod r)) ∪ P.biUnion collSet := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    rcases hx.2 with rfl | ⟨i, j, hij, hne, heq⟩
    · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
      simp only [collSet, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact heq
  calc
    ((Finset.univ \ Atoms).filter (residualRecovered A)).card
      ≤ (({A.guess} : Finset (ZMod r)) ∪ P.biUnion collSet).card := Finset.card_le_card hsub
    _ ≤ ({A.guess} : Finset (ZMod r)).card + (P.biUnion collSet).card := Finset.card_union_le _ _
    _ ≤ 1 + ∑ p ∈ P, (collSet p).card := by
          rw [Finset.card_singleton]
          exact Nat.add_le_add_left Finset.card_biUnion_le 1
    _ ≤ 1 + ∑ _p ∈ P, 1 := by
          apply Nat.add_le_add_left
          apply Finset.sum_le_sum
          intro p _
          dsimp only [collSet]
          split_ifs with hne
          · exact residual_pair_card_le_one (A.a p.1) (A.b p.1) (A.a p.2) (A.b p.2) hne
          · simp
    _ = 1 + P.card := by simp
    _ = 1 + (T + 2).choose 2 := by rw [card_fin_lt_pairs (T + 2)]

/-- Cardinality of the residual set `Finset.univ \ Atoms` equals `r - Atoms.card`. -/
theorem residual_set_card {r : ℕ} [Fact r.Prime] (Atoms : Finset (ZMod r)) :
    (Finset.univ \ Atoms).card = r - Atoms.card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card r]

/-- Conditional residual recovery probability bound over `ℚ`:
    under a uniform residual distribution on the `r - m` unknown scalars (`m = Atoms.card < r`),
    `Pr[succ | x ∈ Residual] ≤ (1 + C(T + 2, 2)) / (r - m)`. -/
theorem residual_ggm_cond_prob_le {r m T : ℕ} [Fact r.Prime]
    (Atoms : Finset (ZMod r)) (hcard : Atoms.card = m) (hmr : m < r)
    (A : ResidualGGMAdv r T) [DecidablePred (residualRecovered A)] :
    (((Finset.univ \ Atoms).filter (residualRecovered A)).card : ℚ) /
      ((Finset.univ \ Atoms).card : ℚ) ≤
    ((1 + (T + 2).choose 2 : ℕ) : ℚ) / ((r - m : ℕ) : ℚ) := by
  rw [residual_set_card Atoms, hcard]
  have hpos : (0 : ℚ) < ((r - m : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (residual_ggm_recovered_card_le Atoms A)) hpos.le

/-- Exact residual square-root query barrier over `ℝ`:
    if a `T`-query generic-group solver recovers a `δ`-fraction (`0 < δ`) of the `r - m` residual
    scalars, then `Real.sqrt (δ * (r - m : ℝ)) ≤ (T : ℝ) + 2` (and at `δ = 1/2`,
    `Real.sqrt ((r - m : ℝ) / 2) ≤ (T : ℝ) + 2`). -/
theorem residual_ggm_sqrt_query_barrier {r m T : ℕ} [Fact r.Prime]
    (Atoms : Finset (ZMod r)) (hcard : Atoms.card = m) (hmr : m < r)
    (A : ResidualGGMAdv r T) [DecidablePred (residualRecovered A)]
    (δ : ℝ) (_hδ : 0 ≤ δ)
    (hsucc : δ ≤ (((Finset.univ \ Atoms).filter (residualRecovered A)).card : ℝ) /
      ((Finset.univ \ Atoms).card : ℝ)) :
    Real.sqrt (δ * ((r - m : ℕ) : ℝ)) ≤ (T : ℝ) + 2 := by
  have hres_card : (Finset.univ \ Atoms).card = r - m := by
    rw [residual_set_card Atoms, hcard]
  rw [hres_card] at hsucc
  have hpos : (0 : ℝ) < ((r - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrec : (((Finset.univ \ Atoms).filter (residualRecovered A)).card : ℝ) ≤
      ((1 + (T + 2).choose 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (residual_ggm_recovered_card_le Atoms A)
  have hchoose_le_sq : 1 + (T + 2).choose 2 ≤ (T + 2) ^ 2 := by
    have hch : 2 * (T + 2).choose 2 = (T + 2) * (T + 1) := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ (T + 2) * (T + 1) := by
        rcases Nat.even_or_odd T with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
        · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
      exact Nat.mul_div_cancel' hdvd
    have hsq : 2 * (1 + (T + 2).choose 2) ≤ 2 * (T + 2) ^ 2 := by
      have : 2 * (1 + (T + 2).choose 2) = 2 + (T + 2) * (T + 1) := by omega
      rw [this]
      nlinarith
    omega
  have hchoose_r : ((1 + (T + 2).choose 2 : ℕ) : ℝ) ≤ ((T : ℝ) + 2) ^ 2 := by
    calc
      ((1 + (T + 2).choose 2 : ℕ) : ℝ) ≤ (((T + 2) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hchoose_le_sq
      _ = ((T : ℝ) + 2) ^ 2 := by push_cast; ring
  have hmul : δ * ((r - m : ℕ) : ℝ) ≤ ((T : ℝ) + 2) ^ 2 := by
    have h1 : δ * ((r - m : ℕ) : ℝ) ≤
        (((Finset.univ \ Atoms).filter (residualRecovered A)).card : ℝ) :=
      (le_div_iff₀ hpos).mp hsucc
    exact le_trans h1 (le_trans hrec hchoose_r)
  have hTnonneg : (0 : ℝ) ≤ (T : ℝ) + 2 := by positivity
  calc
    Real.sqrt (δ * ((r - m : ℕ) : ℝ))
      ≤ Real.sqrt (((T : ℝ) + 2) ^ 2) := Real.sqrt_le_sqrt hmul
    _ = (T : ℝ) + 2 := Real.sqrt_sq hTnonneg

/-- Exact finite expected-query lower bound on `Residual` from the Shoup tail bound:
    if a residual generic-group solver's query-count function `Q : ZMod r → ℕ` satisfies the
    Shoup cutoff property at query budget `q` (`|{x ∈ Residual | Q x ≤ q}| ≤ 1 + C(q + 2, 2)`),
    then its exact conditional expected work `E[Q | Residual]` satisfies
    `E[Q | Residual] ≥ (q + 1) * (1 - (1 + C(q + 2, 2)) / (r - m))`.
    In particular, whenever `2 * (1 + C(q + 2, 2)) ≤ r - m`, `E[Q | Residual] ≥ (q + 1) / 2`! -/
theorem residual_ggm_expected_queries_lower_bound {r m q : ℕ} [Fact r.Prime]
    (Atoms : Finset (ZMod r)) (hcard : Atoms.card = m) (hmr : m < r)
    (Q : ZMod r → ℕ)
    (htail : ((Finset.univ \ Atoms).filter (fun x => Q x ≤ q)).card ≤ 1 + (q + 2).choose 2) :
    let Res := Finset.univ \ Atoms
    let E_res : ℚ := (∑ x ∈ Res, (Q x : ℚ)) / (Res.card : ℚ)
    ((q + 1 : ℕ) : ℚ) * (1 - ((1 + (q + 2).choose 2 : ℕ) : ℚ) / ((r - m : ℕ) : ℚ)) ≤ E_res ∧
    (2 * (1 + (q + 2).choose 2) ≤ r - m → ((q + 1 : ℕ) : ℚ) / 2 ≤ E_res) := by
  dsimp only
  set Res := Finset.univ \ Atoms
  have hRcard : Res.card = r - m := by
    rw [residual_set_card Atoms, hcard]
  have hRpos : (0 : ℚ) < (Res.card : ℚ) := by
    rw [hRcard]; exact Nat.cast_pos.mpr (by omega)
  let Fast := Res.filter (fun x => Q x ≤ q)
  let Slow := Res.filter (fun x => ¬ Q x ≤ q)
  have hpart : Res.card = Fast.card + Slow.card :=
    (Finset.card_filter_add_card_filter_not (fun x => Q x ≤ q)).symm
  have hsum_ge : (Slow.card : ℚ) * ((q + 1 : ℕ) : ℚ) ≤ ∑ x ∈ Res, (Q x : ℚ) := by
    have hsub : Slow ⊆ Res := Finset.filter_subset _ _
    calc
      (Slow.card : ℚ) * ((q + 1 : ℕ) : ℚ)
        = ∑ _x ∈ Slow, ((q + 1 : ℕ) : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Slow, (Q x : ℚ) := by
            apply Finset.sum_le_sum
            intro x hx
            simp only [Slow, Finset.mem_filter] at hx
            exact Nat.cast_le.mpr (by omega)
      _ ≤ ∑ x ∈ Res, (Q x : ℚ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.cast_nonneg _)
  have hSlow_ge : (Res.card : ℚ) - ((1 + (q + 2).choose 2 : ℕ) : ℚ) ≤ (Slow.card : ℚ) := by
    have hfast : (Fast.card : ℚ) ≤ ((1 + (q + 2).choose 2 : ℕ) : ℚ) := Nat.cast_le.mpr htail
    have hpart_q : (Res.card : ℚ) = (Fast.card : ℚ) + (Slow.card : ℚ) := by exact_mod_cast hpart
    linarith
  have hmain :
      ((q + 1 : ℕ) : ℚ) * (1 - ((1 + (q + 2).choose 2 : ℕ) : ℚ) / ((r - m : ℕ) : ℚ)) ≤
      (∑ x ∈ Res, (Q x : ℚ)) / (Res.card : ℚ) := by
    have h1 :
        ((q + 1 : ℕ) : ℚ) * ((Res.card : ℚ) - ((1 + (q + 2).choose 2 : ℕ) : ℚ)) ≤
        ∑ x ∈ Res, (Q x : ℚ) := by
      have hq0 : (0 : ℚ) ≤ ((q + 1 : ℕ) : ℚ) := Nat.cast_nonneg _
      nlinarith
    have hdiv := div_le_div_of_nonneg_right h1 hRpos.le
    have hRne : (Res.card : ℚ) ≠ 0 := ne_of_gt hRpos
    have hrewrite :
        ((q + 1 : ℕ) : ℚ) * ((Res.card : ℚ) - ((1 + (q + 2).choose 2 : ℕ) : ℚ)) / (Res.card : ℚ) =
        ((q + 1 : ℕ) : ℚ) * (1 - ((1 + (q + 2).choose 2 : ℕ) : ℚ) / ((r - m : ℕ) : ℚ)) := by
      rw [hRcard] at hRne ⊢
      field_simp [hRne]
    rw [hrewrite] at hdiv
    exact hdiv
  refine ⟨hmain, ?_⟩
  intro hhalf
  have hhalf_q : (2 : ℚ) * ((1 + (q + 2).choose 2 : ℕ) : ℚ) ≤ ((r - m : ℕ) : ℚ) := by
    exact_mod_cast hhalf
  have hrm_pos : (0 : ℚ) < ((r - m : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hfrac : ((1 + (q + 2).choose 2 : ℕ) : ℚ) / ((r - m : ℕ) : ℚ) ≤ (1 : ℚ) / 2 := by
    rw [div_le_iff₀ hrm_pos]
    linarith
  have hq0 : (0 : ℚ) ≤ ((q + 1 : ℕ) : ℚ) := Nat.cast_nonneg _
  have hstep : ((q + 1 : ℕ) : ℚ) / 2 ≤
      ((q + 1 : ℕ) : ℚ) * (1 - ((1 + (q + 2).choose 2 : ℕ) : ℚ) / ((r - m : ℕ) : ℚ)) := by
    nlinarith
  exact le_trans hstep hmain

/-- Unified end-to-end cost-sensitive heavy-atom + adaptive path-mixture + residual `Ω(√(r - m))`
    barrier: combining `adaptive_path_mixture_lower_bound`, `policyWork_tail_floor`, and
    `residual_ggm_expected_queries_lower_bound` at any Shoup half-cutoff `q` (`2*(1+C(q+2,2)) ≤ r - m`,
    e.g. `q = Θ(√(r - m))`), every finite adaptive checking-order mixture has expected total work
    at least `weightedExpectedWork p w π₀ ((q + 1) / 2)`, and every arbitrary adaptive decision-tree
    mixture (even allowing early aborts) has expected total work at least `tailMass p * ((q + 1) / 2)`. -/
theorem unified_cost_sensitive_residual_barrier {r m q : ℕ} [Fact r.Prime]
    {Ω : Type*} [Fintype Ω]
    (Atoms : Finset (ZMod r)) (hcard : Atoms.card = m) (hmr : m < r)
    (p w : Fin m → ℚ) (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i < 1)
    (hw : ∀ i, 0 < w i) (π₀ : Equiv.Perm (Fin m)) (hanti : isRatioAntitone p w π₀)
    (Q : ZMod r → ℕ)
    (htail : ((Finset.univ \ Atoms).filter (fun x => Q x ≤ q)).card ≤ 1 + (q + 2).choose 2)
    (hhalf : 2 * (1 + (q + 2).choose 2) ≤ r - m)
    (μ : Ω → ℚ) (hμ_nonneg : ∀ ω, 0 ≤ μ ω) (hμ_sum : ∑ ω : Ω, μ ω = 1)
    (paths : Ω → Equiv.Perm (Fin m)) (policies : Ω → AdaptivePolicy m) :
    let Res := Finset.univ \ Atoms
    let E_res : ℚ := (∑ x ∈ Res, (Q x : ℚ)) / (Res.card : ℚ)
    weightedExpectedWork p w π₀ (((q + 1 : ℕ) : ℚ) / 2) ≤
      ∑ ω : Ω, μ ω * weightedExpectedWork p w (paths ω) E_res ∧
    tailMass p * (((q + 1 : ℕ) : ℚ) / 2) ≤
      ∑ ω : Ω, μ ω * policyWork p w E_res ∅ (policies ω) := by
  dsimp only
  set Res := Finset.univ \ Atoms
  set E_res : ℚ := (∑ x ∈ Res, (Q x : ℚ)) / (Res.card : ℚ)
  have hEge : ((q + 1 : ℕ) : ℚ) / 2 ≤ E_res :=
    (residual_ggm_expected_queries_lower_bound Atoms hcard hmr Q htail).2 hhalf
  have htail_pos : 0 < tailMass p := by unfold tailMass; linarith
  have hE0 : 0 ≤ E_res := le_trans (by positivity) hEge
  constructor
  · have hmono : weightedExpectedWork p w π₀ (((q + 1 : ℕ) : ℚ) / 2) ≤
        weightedExpectedWork p w π₀ E_res := by
      unfold weightedExpectedWork
      nlinarith
    exact le_trans hmono
      (adaptive_path_mixture_lower_bound p w hw π₀ hanti E_res μ hμ_nonneg hμ_sum paths)
  · have hfloor := adaptive_tree_mixture_tail_floor p w hp (le_of_lt hpsum) hw E_res hE0
      μ hμ_nonneg hμ_sum policies
    have hmono : tailMass p * (((q + 1 : ℕ) : ℚ) / 2) ≤ tailMass p * E_res :=
      mul_le_mul_of_nonneg_left hEge (le_of_lt htail_pos)
    exact le_trans hmono hfloor

end CostSensitiveHeavyAtomECDLP
