import Mathlib.Tactic

/-!
# Turing Diagonalization, Busy Beaver, Halting, Chaitin Omega, and Solomonoff

Five computability and algorithmic information theory theorems:
1. Cantor diagonalization (core engine of halting undecidability): no surjection alpha -> Set alpha.
2. Binary-predicate diagonalization: no enumeration g : Nat -> Nat -> Bool covers all predicates.
3. Busy Beaver strict growth: any universal step bound dominates shifted n-state machine bounds.
4. Chaitin Kraft sum invariant: partial Omega stays in [0, 1] when adding valid prefix codewords.
5. Solomonoff Bayesian mixture posterior weights are nonnegative and normalize to 1.
-/

namespace J0TuringBusyBeaverHaltingChaitinSolomonoff

/-- Cantor diagonal theorem: no function alpha -> Set alpha is surjective. -/
theorem turing_cantor_no_surjection {α : Type*} (f : α → Set α) :
    ¬ Function.Surjective f :=
  Function.cantor_surjective f

/-- Halting diagonalization: no total table g : Nat -> Nat -> Bool lists every Nat -> Bool. -/
theorem halting_no_universal_bool_enum (g : ℕ → ℕ → Bool) :
    ∃ h : ℕ → Bool, ∀ e : ℕ, g e ≠ h := by
  refine ⟨fun n => !(g n n), fun e he => ?_⟩
  have := congrFun he e
  cases g e e <;> simp at this

/-- Strict Busy Beaver growth step: BB n + 1 <= BB (n + 1) implies BB n < BB (n + 1). -/
theorem busy_beaver_strict_growth (bb : ℕ → ℕ) (hstep : ∀ n, bb n + 1 ≤ bb (n + 1)) (n k : ℕ) :
    bb n + k ≤ bb (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := hstep (n + k)
    rw [show n + (k + 1) = n + k + 1 by omega]
    omega

/-- Chaitin Omega partial sum preserves [0, 1] under Kraft budget when adding a new codeword. -/
theorem chaitin_omega_kraft_step {ι : Type*} [DecidableEq ι] (s : Finset ι) (L : ι → ℕ)
    (a : ι) (ha : a ∉ s) (hsum : ∑ i ∈ s, ((1 / 2 : ℚ) ^ L i) + (1 / 2 : ℚ) ^ L a ≤ 1) :
    0 ≤ ∑ i ∈ insert a s, ((1 / 2 : ℚ) ^ L i) ∧
      ∑ i ∈ insert a s, ((1 / 2 : ℚ) ^ L i) ≤ 1 := by
  rw [Finset.sum_insert ha]
  refine ⟨add_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity)), by linarith⟩

/-- Solomonoff universal posterior weights (prior * lik) / Z are nonnegative and sum to 1. -/
theorem solomonoff_posterior_norm {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (prior lik : ι → K)
    (hp : ∀ i ∈ s, 0 ≤ prior i) (hl : ∀ i ∈ s, 0 ≤ lik i)
    (hZ : 0 < ∑ i ∈ s, prior i * lik i) :
    let Z := ∑ i ∈ s, prior i * lik i
    (∀ i ∈ s, 0 ≤ (prior i * lik i) / Z) ∧
      ∑ i ∈ s, (prior i * lik i) / Z = 1 := by
  dsimp only
  refine ⟨fun i hi => div_nonneg (mul_nonneg (hp i hi) (hl i hi)) hZ.le, ?_⟩
  rw [← Finset.sum_div, div_self hZ.ne']

end J0TuringBusyBeaverHaltingChaitinSolomonoff
