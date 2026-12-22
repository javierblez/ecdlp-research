import Mathlib.Tactic.Ring

namespace B32A_1

def trSeq {R : Type*} [CommRing R] (t p : R) : ℕ → R
  | 0 => 2
  | 1 => t
  | n + 2 => t * trSeq t p (n + 1) - p * trSeq t p n

def ordE {R : Type*} [CommRing R] (t p : R) (n : ℕ) : R :=
  p ^ n + 1 - trSeq t p n

/-- Hasse-Weil Zeta Function Elliptic-Curve Extension Trace Recurrence, Closed Forms & Subtower
    Divisibility Theorem over ANY `CommRing R`. -/
theorem hasse_weil_trace_recurrence_and_subtowers {R : Type*} [CommRing R]
    (α β t p : R) (hsum : α + β = t) (hprod : α * β = p) :
    (∀ n : ℕ, trSeq t p n = α ^ n + β ^ n) ∧
    (∀ n : ℕ, ordE t p n = (1 - α ^ n) * (1 - β ^ n)) ∧
    (trSeq t p 2 = t ^ 2 - 2 * p ∧
     trSeq t p 3 = t ^ 3 - 3 * p * t ∧
     trSeq t p 4 = t ^ 4 - 4 * p * t ^ 2 + 2 * p ^ 2 ∧
     trSeq t p 6 = t ^ 6 - 6 * p * t ^ 4 + 9 * p ^ 2 * t ^ 2 - 2 * p ^ 3) ∧
    (ordE t p 2 = (p + 1 - t) * (p + 1 + t) ∧
     ordE t p 3 = (p + 1 - t) * (p ^ 2 - p + 1 + t * p + t + t ^ 2) ∧
     ordE t p 4 = ordE t p 2 * (p ^ 2 + 1 + t ^ 2 - 2 * p)) := by
  have htr : ∀ n : ℕ, trSeq t p n = α ^ n + β ^ n := by
    have hpair : ∀ n : ℕ, trSeq t p n = α ^ n + β ^ n ∧ trSeq t p (n + 1) = α ^ (n + 1) + β ^ (n + 1) := by
      intro n
      induction n with
      | zero =>
        refine ⟨by unfold trSeq; ring, ?_⟩
        unfold trSeq; rw [← hsum]; ring
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        show t * trSeq t p (k + 1) - p * trSeq t p k = α ^ (k + 2) + β ^ (k + 2)
        rw [ih.2, ih.1, ← hsum, ← hprod]
        rw [pow_succ, pow_succ, pow_succ, pow_succ]; ring
    exact fun n => (hpair n).1
  refine ⟨htr, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro n
    unfold ordE
    rw [htr n, ← hprod, mul_pow]; ring
  · simp only [trSeq]; ring
  · simp only [trSeq]; ring
  · simp only [trSeq]; ring
  · simp only [trSeq]; ring
  · simp only [ordE, trSeq]; ring
  · simp only [ordE, trSeq]; ring
  · simp only [ordE, trSeq]; ring

end B32A_1
