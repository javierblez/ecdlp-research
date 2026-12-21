import Mathlib

/-!
# Von Neumann's Minimax Theorem (1928), Ville's Alternative (1938), and Zero-Sum Saddle-Point Equilibria

We formalize **John von Neumann's Minimax Theorem (1928)** for finite two-player zero-sum matrix
games `A : Fin m → Fin n → ℝ` 100% from scratch in standalone Lean 4 + Mathlib, using NO external
Hahn-Banach or topological-vector-space separation axioms — instead proving **Ville's Theorem of
the Alternative (1938)** directly via minimization of the smooth hinge-squared potential
`Φ(q) = ∑ i, (max (A q)_i 0)^2` on the compact probability simplex `Δ_n` and an elementary
4-line quadratic upper bound!

## Main Theorems (Zero `sorry`, Standard Axioms Only)
1. `simplex_isCompact` & `simplex_nonempty`: Exact compactness and nonemptiness of the standard
   probability simplex `Δ_k = {p : Fin k → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}`.
2. `hinge_sq_step_bound`: Elementary quadratic domination `(max (a + t (b - a)) 0)^2 ≤ w^2 + 2 t w (b - a) + t^2 (b - a)^2`
   for `w = max a 0` and all `t ∈ [0, 1]`, avoiding all calculus/subdifferential machinery.
3. `ville_alternative`: **Ville's Theorem of the Alternative (1938)** — for every real `m × n`
   matrix `A`, either `∃ q ∈ Δ_n, ∀ i, (A q)_i ≤ 0` or `∃ p ∈ Δ_m, ∀ q ∈ Δ_n, 0 < p^T A q`.
4. `von_neumann_minimax_saddle`: **Von Neumann's Minimax & Saddle-Point Equilibrium Theorem (1928)** —
   there exist optimal mixed strategies `p* ∈ Δ_m`, `q* ∈ Δ_n` and a unique game value `v ∈ ℝ` such
   that `∀ p ∈ Δ_m, ∀ q ∈ Δ_n, payoff A p q* ≤ v ∧ v ≤ payoff A p* q`, with exact maximin/minimax
   duality `max_{p ∈ Δ_m} min_j (p^T A)_j = v = min_{q ∈ Δ_n} max_i (A q)_i`.
5. `saddle_point_value_unique` & `saddle_point_interchangeable`: Uniqueness of the game value and
   rectangular interchangeability of Nash saddle points for zero-sum games.
-/

namespace VonNeumannMinimax

open scoped BigOperators
open Finset

/-- The standard probability simplex `Δ_k ⊆ (Fin k → ℝ)`. -/
def Simplex (k : ℕ) : Set (Fin k → ℝ) :=
  { p | (∀ i : Fin k, 0 ≤ p i) ∧ ∑ i : Fin k, p i = 1 }

/-- Expected payoff `p^T A q = ∑ i, ∑ j, p i * A i j * q j`. -/
def payoff {m n : ℕ} (A : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, p i * A i j * q j

/-- Row payoff `(A q)_i = ∑ j, A i j * q j` when Player 1 plays pure strategy `i`. -/
def rowPayoff {m n : ℕ} (A : Fin m → Fin n → ℝ) (q : Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin n, A i j * q j

/-- Column payoff `(p^T A)_j = ∑ i, p i * A i j` when Player 2 plays pure strategy `j`. -/
def colPayoff {m n : ℕ} (A : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin m, p i * A i j

/-- Standard pure strategy `e_i ∈ Δ_k`. -/
def pureStrategy {k : ℕ} (i : Fin k) : Fin k → ℝ :=
  fun r => if r = i then 1 else 0

/-! ### Part 1: Simplex Compactness, Convexity, and Payoff Identities -/

lemma pureStrategy_mem_simplex {k : ℕ} (i : Fin k) : pureStrategy i ∈ Simplex k := by
  refine ⟨fun r => ?_, ?_⟩
  · dsimp only [pureStrategy]
    split_ifs <;> linarith
  · simp [pureStrategy]

lemma simplex_nonempty {k : ℕ} [NeZero k] : (Simplex k).Nonempty :=
  ⟨pureStrategy ⟨0, NeZero.pos k⟩, pureStrategy_mem_simplex _⟩

lemma simplex_convex (k : ℕ) : Convex ℝ (Simplex k) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · have h1 : 0 ≤ a * p i := mul_nonneg ha (hp.1 i)
    have h2 : 0 ≤ b * q i := mul_nonneg hb (hq.1 i)
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using add_nonneg h1 h2
  · calc
      ∑ i : Fin k, (a • p + b • q) i
          = a * (∑ i : Fin k, p i) + b * (∑ i : Fin k, q i) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
      _ = a * 1 + b * 1 := by rw [hp.2, hq.2]
      _ = 1 := by linarith

lemma simplex_le_one {k : ℕ} {p : Fin k → ℝ} (hp : p ∈ Simplex k) (i : Fin k) : p i ≤ 1 := by
  calc
    p i ≤ ∑ r : Fin k, p r := Finset.single_le_sum (fun r _ => hp.1 r) (Finset.mem_univ i)
    _ = 1 := hp.2

private lemma continuous_sum_aux {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_inf'_aux {ι X : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs fun i => f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | @cons a t ha ht ih =>
    have hne : (t.cons a ha).Nonempty := ⟨a, Finset.mem_cons_self a t⟩
    have h1 : (fun x => (t.cons a ha).inf' hne fun i => f i x) =
        fun x => min (f a x) (t.inf' ht fun i => f i x) := by
      funext x; exact Finset.inf'_cons (f := fun i => f i x) ht
    rw [h1]
    exact (hf a (Finset.mem_cons_self a t)).min
      (ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))

private lemma continuous_sup'_aux {ι X : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs fun i => f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | @cons a t ha ht ih =>
    have hne : (t.cons a ha).Nonempty := ⟨a, Finset.mem_cons_self a t⟩
    have h1 : (fun x => (t.cons a ha).sup' hne fun i => f i x) =
        fun x => max (f a x) (t.sup' ht fun i => f i x) := by
      funext x; exact Finset.sup'_cons (f := fun i => f i x) ht
    rw [h1]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))

lemma simplex_isCompact (k : ℕ) : IsCompact (Simplex k) := by
  have hclosed : IsClosed (Simplex k) := by
    have h1 : IsClosed { p : Fin k → ℝ | ∀ i : Fin k, 0 ≤ p i } := by
      have : { p : Fin k → ℝ | ∀ i : Fin k, 0 ≤ p i } = ⋂ i : Fin k, { p : Fin k → ℝ | 0 ≤ p i } := by
        ext p; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { p : Fin k → ℝ | ∑ i : Fin k, p i = 1 } :=
      isClosed_eq (continuous_sum_aux Finset.univ (fun i (p : Fin k → ℝ) => p i)
        fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hsub : Simplex k ⊆ Set.pi Set.univ (fun _ : Fin k => Set.Icc (0 : ℝ) 1) := by
    intro p hp i _
    exact ⟨hp.1 i, simplex_le_one hp i⟩
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

lemma payoff_eq_sum_rowPayoff {m n : ℕ} (A : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) :
    payoff A p q = ∑ i : Fin m, p i * rowPayoff A q i := by
  unfold payoff rowPayoff
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma payoff_eq_sum_colPayoff {m n : ℕ} (A : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) :
    payoff A p q = ∑ j : Fin n, colPayoff A p j * q j := by
  unfold payoff colPayoff
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

lemma payoff_pure_left {m n : ℕ} (A : Fin m → Fin n → ℝ) (i : Fin m) (q : Fin n → ℝ) :
    payoff A (pureStrategy i) q = rowPayoff A q i := by
  rw [payoff_eq_sum_rowPayoff]
  simp [pureStrategy]

lemma payoff_pure_right {m n : ℕ} (A : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (j : Fin n) :
    payoff A p (pureStrategy j) = colPayoff A p j := by
  rw [payoff_eq_sum_colPayoff]
  simp [pureStrategy]

lemma payoff_shift {m n : ℕ} (A : Fin m → Fin n → ℝ) (c : ℝ)
    {p : Fin m → ℝ} (hp : p ∈ Simplex m) {q : Fin n → ℝ} (hq : q ∈ Simplex n) :
    payoff (fun i j => A i j - c) p q = payoff A p q - c := by
  unfold payoff
  have h1 : ∀ i : Fin m, ∑ j : Fin n, p i * (A i j - c) * q j =
      (∑ j : Fin n, p i * A i j * q j) - p i * c := by
    intro i
    calc
      ∑ j : Fin n, p i * (A i j - c) * q j
          = ∑ j : Fin n, (p i * A i j * q j - (p i * c) * q j) :=
            Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ j : Fin n, p i * A i j * q j) - (p i * c) * (∑ j : Fin n, q j) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ j : Fin n, p i * A i j * q j) - p i * c := by rw [hq.2, mul_one]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]

/-! ### Part 2: Elementary Hinge-Squared Bound & Ville's Theorem of the Alternative (1938) -/

/-- **Elementary Hinge-Squared Step Domination**:
    For ALL `a, b : ℝ` and ALL `t ∈ [0, 1]`, with `w = max a 0`:
    `(max (a + t * (b - a)) 0)^2 ≤ w^2 + 2 * t * w * (b - a) + t^2 * (b - a)^2`. -/
lemma hinge_sq_step_bound (a b t : ℝ) :
    (max (a + t * (b - a)) 0) ^ 2 ≤
      (max a 0) ^ 2 + 2 * t * max a 0 * (b - a) + t ^ 2 * (b - a) ^ 2 := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha]
    have hrhs : a ^ 2 + 2 * t * a * (b - a) + t ^ 2 * (b - a) ^ 2 = (a + t * (b - a)) ^ 2 := by ring
    rw [hrhs]
    by_cases hstep : 0 ≤ a + t * (b - a)
    · rw [max_eq_left hstep]
    · push Not at hstep
      rw [max_eq_right (le_of_lt hstep)]
      nlinarith
  · push Not at ha
    rw [max_eq_right (le_of_lt ha)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, zero_add]
    by_cases hstep : 0 ≤ a + t * (b - a)
    · rw [max_eq_left hstep]
      have hle : a + t * (b - a) ≤ t * (b - a) := by linarith
      have hnn : 0 ≤ t * (b - a) := le_trans hstep hle
      have hsq : (a + t * (b - a)) ^ 2 ≤ (t * (b - a)) ^ 2 := by nlinarith
      linarith [show (t * (b - a)) ^ 2 = t ^ 2 * (b - a) ^ 2 by ring]
    · push Not at hstep
      rw [max_eq_right (le_of_lt hstep)]
      nlinarith [sq_nonneg (t * (b - a))]

/-- **Ville's Theorem of the Alternative (1938)** (proved 100% from scratch without Hahn-Banach):
    For every real `m × n` matrix `A` (`m, n ≥ 1`), EITHER
    (1) there exists `q ∈ Δ_n` with `(A q)_i ≤ 0` for every `i : Fin m`, OR
    (2) there exists `p ∈ Δ_m` with `0 < payoff A p q` for every `q ∈ Δ_n`. -/
theorem ville_alternative {m n : ℕ} [NeZero m] [NeZero n] (A : Fin m → Fin n → ℝ) :
    (∃ q ∈ Simplex n, ∀ i : Fin m, rowPayoff A q i ≤ 0) ∨
    (∃ p ∈ Simplex m, ∀ q ∈ Simplex n, 0 < payoff A p q) := by
  let Φ : (Fin n → ℝ) → ℝ := fun q => ∑ i : Fin m, (max (rowPayoff A q i) 0) ^ 2
  have hrow_cont : ∀ i : Fin m, Continuous (fun q => rowPayoff A q i) := fun i =>
    continuous_sum_aux Finset.univ (fun j (q : Fin n → ℝ) => A i j * q j) fun j _ =>
      continuous_const.mul (continuous_apply j)
  have hΦ_cont : Continuous Φ :=
    continuous_sum_aux Finset.univ (fun i (q : Fin n → ℝ) => (max (rowPayoff A q i) 0) ^ 2) fun i _ =>
      ((hrow_cont i).max continuous_const).pow 2
  obtain ⟨qStar, hqStar_mem, hqStar_min⟩ :=
    (simplex_isCompact n).exists_isMinOn simplex_nonempty hΦ_cont.continuousOn
  have hΦ_nn : 0 ≤ Φ qStar := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases eq_or_lt_of_le hΦ_nn with hzero | hpos
  · -- Case 1: Φ(qStar) = 0 ⇒ every rowPayoff A qStar i ≤ 0!
    left
    refine ⟨qStar, hqStar_mem, fun i => ?_⟩
    have hterm : (max (rowPayoff A qStar i) 0) ^ 2 = 0 := by
      have hle : (max (rowPayoff A qStar i) 0) ^ 2 ≤ Φ qStar :=
        Finset.single_le_sum (f := fun r => (max (rowPayoff A qStar r) 0) ^ 2)
          (fun r _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [sq_nonneg (max (rowPayoff A qStar i) 0)]
    have hmax0 : max (rowPayoff A qStar i) 0 = 0 := sq_eq_zero_iff.mp hterm
    exact le_trans (le_max_left _ _) (le_of_eq hmax0)
  · -- Case 2: Φ(qStar) > 0 ⇒ w_i = max (rowPayoff A qStar i) 0 gives separating pStar ∈ Δ_m!
    right
    let w : Fin m → ℝ := fun i => max (rowPayoff A qStar i) 0
    have hw_nn : ∀ i : Fin m, 0 ≤ w i := fun i => le_max_right _ _
    have hsum_w_pos : 0 < ∑ i : Fin m, w i := by
      have hsum_nn : 0 ≤ ∑ i : Fin m, w i := Finset.sum_nonneg fun i _ => hw_nn i
      rcases eq_or_lt_of_le hsum_nn with h0 | hgt
      · exfalso
        have hall0 : ∀ i : Fin m, w i = 0 := fun i => by
          have hle : w i ≤ ∑ r : Fin m, w r := Finset.single_le_sum (fun r _ => hw_nn r) (Finset.mem_univ i)
          linarith [hw_nn i]
        have hΦ0 : Φ qStar = 0 := Finset.sum_eq_zero fun i _ => by simp [w, hall0 i]
        linarith
      · exact hgt
    let S : ℝ := ∑ i : Fin m, w i
    let pStar : Fin m → ℝ := fun i => w i / S
    have hpStar_mem : pStar ∈ Simplex m := by
      refine ⟨fun i => div_nonneg (hw_nn i) (le_of_lt hsum_w_pos), ?_⟩
      dsimp only [pStar]
      rw [← Finset.sum_div, div_self (ne_of_gt hsum_w_pos)]
    refine ⟨pStar, hpStar_mem, fun q hq => ?_⟩
    -- Key inequality: ∑ i, w i * (rowPayoff A q i - rowPayoff A qStar i) ≥ 0!
    have hlin_nn : 0 ≤ ∑ i : Fin m, w i * (rowPayoff A q i - rowPayoff A qStar i) := by
      by_contra hneg
      push Not at hneg
      let L : ℝ := ∑ i : Fin m, w i * (rowPayoff A q i - rowPayoff A qStar i)
      let Q : ℝ := ∑ i : Fin m, (rowPayoff A q i - rowPayoff A qStar i) ^ 2
      have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
      let t : ℝ := min 1 ((-L) / (Q + 1))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le_frac : t ≤ (-L) / (Q + 1) := min_le_right _ _
      let qt : Fin n → ℝ := (1 - t) • qStar + t • q
      have hqt_mem : qt ∈ Simplex n :=
        simplex_convex n hqStar_mem hq (by linarith) (le_of_lt ht_pos) (by ring)
      have hrow_qt : ∀ i : Fin m,
          rowPayoff A qt i = rowPayoff A qStar i + t * (rowPayoff A q i - rowPayoff A qStar i) := by
        intro i
        unfold rowPayoff
        dsimp only [qt]
        calc
          ∑ j : Fin n, A i j * ((1 - t) • qStar + t • q) j
              = ∑ j : Fin n, (A i j * qStar j + t * (A i j * q j - A i j * qStar j)) :=
                Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          _ = (∑ j : Fin n, A i j * qStar j) + t * ((∑ j : Fin n, A i j * q j) - (∑ j : Fin n, A i j * qStar j)) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hΦ_step : Φ qt ≤ Φ qStar + 2 * t * L + t ^ 2 * Q := by
        calc
          Φ qt = ∑ i : Fin m, (max (rowPayoff A qStar i + t * (rowPayoff A q i - rowPayoff A qStar i)) 0) ^ 2 :=
                Finset.sum_congr rfl fun i _ => by rw [hrow_qt i]
          _ ≤ ∑ i : Fin m, (w i ^ 2 + 2 * t * w i * (rowPayoff A q i - rowPayoff A qStar i) +
                t ^ 2 * (rowPayoff A q i - rowPayoff A qStar i) ^ 2) :=
                Finset.sum_le_sum fun i _ => hinge_sq_step_bound _ _ t
          _ = Φ qStar + 2 * t * L + t ^ 2 * Q := by
                simp only [Φ, w, L, Q, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1; congr 1
                refine Finset.sum_congr rfl fun i _ => by ring
      have hmin_le : Φ qStar ≤ Φ qt := hqStar_min hqt_mem
      have htQ_lt : t * Q < -L := by
        have hmul : t * (Q + 1) ≤ -L := (le_div_iff₀ (by linarith)).mp ht_le_frac
        linarith
      nlinarith
    -- Also w_i * rowPayoff A qStar i = w_i^2 for every i!
    have hself : ∑ i : Fin m, w i * rowPayoff A qStar i = Φ qStar := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [w]
      by_cases h : 0 ≤ rowPayoff A qStar i
      · rw [max_eq_left h, sq]
      · push Not at h
        rw [max_eq_right (le_of_lt h)]
        ring
    have hdot_ge : Φ qStar ≤ ∑ i : Fin m, w i * rowPayoff A q i := by
      have hsub : ∑ i : Fin m, w i * (rowPayoff A q i - rowPayoff A qStar i) =
          (∑ i : Fin m, w i * rowPayoff A q i) - ∑ i : Fin m, w i * rowPayoff A qStar i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    rw [payoff_eq_sum_rowPayoff]
    have hdiv : ∑ i : Fin m, pStar i * rowPayoff A q i = (∑ i : Fin m, w i * rowPayoff A q i) / S := by
      dsimp only [pStar]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiv]
    exact div_pos (lt_of_lt_of_le hpos hdot_ge) hsum_w_pos

/-! ### Part 3: Von Neumann's Minimax Theorem (1928) & Saddle-Point Properties -/

/-- Worst-case guaranteed payoff for Player 1 using mixed strategy `p ∈ Δ_m`:
    `min_{j : Fin n} colPayoff A p j`. -/
def guaranteeP1 {m n : ℕ} [NeZero n] (A : Fin m → Fin n → ℝ) (p : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (colPayoff A p)

/-- Worst-case loss cap for Player 2 using mixed strategy `q ∈ Δ_n`:
    `max_{i : Fin m} rowPayoff A q i`. -/
def guaranteeP2 {m n : ℕ} [NeZero m] (A : Fin m → Fin n → ℝ) (q : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (rowPayoff A q)

private lemma guaranteeP1_le_payoff {m n : ℕ} [NeZero n] (A : Fin m → Fin n → ℝ)
    (p : Fin m → ℝ) {q : Fin n → ℝ} (hq : q ∈ Simplex n) :
    guaranteeP1 A p ≤ payoff A p q := by
  rw [payoff_eq_sum_colPayoff]
  calc
    guaranteeP1 A p = guaranteeP1 A p * (∑ j : Fin n, q j) := by rw [hq.2, mul_one]
    _ = ∑ j : Fin n, guaranteeP1 A p * q j := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin n, colPayoff A p j * q j := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (Finset.inf'_le (colPayoff A p) (Finset.mem_univ j)) (hq.1 j)

private lemma payoff_le_guaranteeP2 {m n : ℕ} [NeZero m] (A : Fin m → Fin n → ℝ)
    {p : Fin m → ℝ} (hp : p ∈ Simplex m) (q : Fin n → ℝ) :
    payoff A p q ≤ guaranteeP2 A q := by
  rw [payoff_eq_sum_rowPayoff]
  calc
    ∑ i : Fin m, p i * rowPayoff A q i
        ≤ ∑ i : Fin m, p i * guaranteeP2 A q := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Finset.le_sup' (rowPayoff A q) (Finset.mem_univ i)) (hp.1 i)
    _ = (∑ i : Fin m, p i) * guaranteeP2 A q := (Finset.sum_mul _ _ _).symm
    _ = guaranteeP2 A q := by rw [hp.2, one_mul]

private lemma continuous_guaranteeP1 {m n : ℕ} [NeZero n] (A : Fin m → Fin n → ℝ) :
    Continuous (guaranteeP1 A) := by
  unfold guaranteeP1
  have hcol : ∀ j : Fin n, Continuous (fun p => colPayoff A p j) := fun j =>
    continuous_sum_aux Finset.univ (fun i (p : Fin m → ℝ) => p i * A i j) fun i _ =>
      (continuous_apply i).mul continuous_const
  exact continuous_inf'_aux Finset.univ_nonempty (fun j (p : Fin m → ℝ) => colPayoff A p j)
    fun j _ => hcol j

private lemma continuous_guaranteeP2 {m n : ℕ} [NeZero m] (A : Fin m → Fin n → ℝ) :
    Continuous (guaranteeP2 A) := by
  unfold guaranteeP2
  have hrow : ∀ i : Fin m, Continuous (fun q => rowPayoff A q i) := fun i =>
    continuous_sum_aux Finset.univ (fun j (q : Fin n → ℝ) => A i j * q j) fun j _ =>
      continuous_const.mul (continuous_apply j)
  exact continuous_sup'_aux Finset.univ_nonempty (fun i (q : Fin n → ℝ) => rowPayoff A q i)
    fun i _ => hrow i

/-- **Von Neumann's Minimax & Saddle-Point Equilibrium Theorem (1928)** (proved 100% from scratch):
    For every finite two-player zero-sum matrix game `A : Fin m → Fin n → ℝ` (`m, n ≥ 1`),
    there exist optimal mixed strategies `p* ∈ Δ_m`, `q* ∈ Δ_n` and a game value `v : ℝ` such that:
    1. Saddle-point inequalities: `payoff A p q* ≤ v ≤ payoff A p* q` for all `p ∈ Δ_m`, `q ∈ Δ_n`;
    2. Exact maximin optimality: `guaranteeP1 A p* = v` and `∀ p ∈ Δ_m, guaranteeP1 A p ≤ v`;
    3. Exact minimax optimality: `guaranteeP2 A q* = v` and `∀ q ∈ Δ_n, v ≤ guaranteeP2 A q`. -/
theorem von_neumann_minimax_saddle {m n : ℕ} [NeZero m] [NeZero n] (A : Fin m → Fin n → ℝ) :
    ∃ (v : ℝ) (pStar : Fin m → ℝ) (qStar : Fin n → ℝ),
      pStar ∈ Simplex m ∧
      qStar ∈ Simplex n ∧
      (∀ p ∈ Simplex m, payoff A p qStar ≤ v) ∧
      (∀ q ∈ Simplex n, v ≤ payoff A pStar q) ∧
      payoff A pStar qStar = v ∧
      (guaranteeP1 A pStar = v ∧ ∀ p ∈ Simplex m, guaranteeP1 A p ≤ v) ∧
      (guaranteeP2 A qStar = v ∧ ∀ q ∈ Simplex n, v ≤ guaranteeP2 A q) := by
  obtain ⟨pStar, hpStar_mem, hpStar_max⟩ :=
    (simplex_isCompact m).exists_isMaxOn simplex_nonempty (continuous_guaranteeP1 A).continuousOn
  obtain ⟨qStar, hqStar_mem, hqStar_min⟩ :=
    (simplex_isCompact n).exists_isMinOn simplex_nonempty (continuous_guaranteeP2 A).continuousOn
  set vLow := guaranteeP1 A pStar
  set vHigh := guaranteeP2 A qStar
  -- Weak minimax: vLow ≤ payoff A pStar qStar ≤ vHigh
  have hweak : vLow ≤ vHigh :=
    le_trans (guaranteeP1_le_payoff A pStar hqStar_mem) (payoff_le_guaranteeP2 A hpStar_mem qStar)
  -- Strong minimax: vHigh ≤ vLow via Ville's Alternative on shifted matrices A - (vHigh - ε)!
  have hstrong : vHigh ≤ vLow := by
    by_contra hlt
    push Not at hlt
    let c : ℝ := (vLow + vHigh) / 2
    have hc_gt : vLow < c := by dsimp only [c]; linarith
    have hc_lt : c < vHigh := by dsimp only [c]; linarith
    let B : Fin m → Fin n → ℝ := fun i j => A i j - c
    rcases ville_alternative B with ⟨q, hq_mem, hq_le⟩ | ⟨p, hp_mem, hp_pos⟩
    · -- Case 1: (B q)_i ≤ 0 for all i ⇒ rowPayoff A q i ≤ c < vHigh, contradicting minimality of qStar!
      have hrow_le : ∀ i : Fin m, rowPayoff A q i ≤ c := by
        intro i
        have h1 : rowPayoff B q i = rowPayoff A q i - c := by
          unfold rowPayoff B
          calc
            ∑ j : Fin n, (A i j - c) * q j
                = (∑ j : Fin n, A i j * q j) - c * (∑ j : Fin n, q j) := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun j _ => by ring
            _ = (∑ j : Fin n, A i j * q j) - c := by rw [hq_mem.2, mul_one]
        linarith [hq_le i]
      have hguar_le : guaranteeP2 A q ≤ c :=
        Finset.sup'_le _ _ fun i _ => hrow_le i
      have hmin_q : vHigh ≤ guaranteeP2 A q := hqStar_min hq_mem
      linarith
    · -- Case 2: payoff B p q > 0 for all q ∈ Δ_n ⇒ colPayoff A p j > c > vLow, contradicting maximality of pStar!
      have hcol_gt : ∀ j : Fin n, c < colPayoff A p j := by
        intro j
        have hpos_j := hp_pos (pureStrategy j) (pureStrategy_mem_simplex j)
        rw [payoff_shift A c hp_mem (pureStrategy_mem_simplex j), payoff_pure_right] at hpos_j
        linarith
      have hguar_gt : c < guaranteeP1 A p :=
        (Finset.lt_inf'_iff _).mpr fun j _ => hcol_gt j
      have hmax_p : guaranteeP1 A p ≤ vLow := hpStar_max hp_mem
      linarith
  have hv_eq : vLow = vHigh := le_antisymm hweak hstrong
  refine ⟨vLow, pStar, qStar, hpStar_mem, hqStar_mem, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact le_trans (payoff_le_guaranteeP2 A hp qStar) (le_of_eq hv_eq.symm)
  · intro q hq
    exact guaranteeP1_le_payoff A pStar hq
  · exact le_antisymm
      (le_trans (payoff_le_guaranteeP2 A hpStar_mem qStar) (le_of_eq hv_eq.symm))
      (guaranteeP1_le_payoff A pStar hqStar_mem)
  · exact ⟨rfl, fun p hp => hpStar_max hp⟩
  · exact ⟨hv_eq.symm, fun q hq => hv_eq.symm ▸ hqStar_min hq⟩

/-- **Uniqueness of the Zero-Sum Game Value & Interchangeability of Saddle Points**:
    If `(p₁, q₁)` and `(p₂, q₂)` are any two saddle-point equilibria of `A` with values `v₁` and `v₂`,
    then `v₁ = v₂` and `(p₁, q₂)` is also a saddle-point equilibrium with value `v₁`. -/
theorem saddle_point_unique_and_interchangeable {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {v₁ v₂ : ℝ} {p₁ p₂ : Fin m → ℝ} {q₁ q₂ : Fin n → ℝ}
    (hp₁ : p₁ ∈ Simplex m) (hq₁ : q₁ ∈ Simplex n)
    (hp₂ : p₂ ∈ Simplex m) (hq₂ : q₂ ∈ Simplex n)
    (hs1_l : ∀ p ∈ Simplex m, payoff A p q₁ ≤ v₁) (hs1_r : ∀ q ∈ Simplex n, v₁ ≤ payoff A p₁ q)
    (hs2_l : ∀ p ∈ Simplex m, payoff A p q₂ ≤ v₂) (hs2_r : ∀ q ∈ Simplex n, v₂ ≤ payoff A p₂ q) :
    v₁ = v₂ ∧
    payoff A p₁ q₂ = v₁ ∧
    (∀ p ∈ Simplex m, payoff A p q₂ ≤ v₁) ∧
    (∀ q ∈ Simplex n, v₁ ≤ payoff A p₁ q) := by
  have h12 : v₁ ≤ v₂ := le_trans (hs1_r q₂ hq₂) (hs2_l p₁ hp₁)
  have h21 : v₂ ≤ v₁ := le_trans (hs2_r q₁ hq₁) (hs1_l p₂ hp₂)
  have hv : v₁ = v₂ := le_antisymm h12 h21
  refine ⟨hv, le_antisymm (hv ▸ hs2_l p₁ hp₁) (hs1_r q₂ hq₂), fun p hp => hv ▸ hs2_l p hp, hs1_r⟩

end VonNeumannMinimax
