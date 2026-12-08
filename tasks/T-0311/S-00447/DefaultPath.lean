import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Card

open Polynomial

namespace DefaultPath

inductive Tree (K : Type*) [Field K] where
  | leaf (guesses : Finset K)
  | test (q : K[X]) (yes no : Tree K)

variable {K : Type*} [Field K] [DecidableEq K]

def evaluate (x : K) : Tree K → Finset K
  | .leaf s => s
  | .test q yes no => if q.eval x = 0 then evaluate x yes else evaluate x no

/-- This walk records the queried polynomials, with repetitions, and the terminal list. -/
noncomputable def trace : Tree K → List K[X] × Finset K
  | .leaf s => ([], s)
  | .test q yes no =>
    let tail := if q = 0 then trace yes else trace no
    (q :: tail.1, tail.2)

/-- An input can leave the trace only at a root of a nonzero polynomial on it. -/
noncomputable def exceptions : List K[X] → Finset K
  | [] => ∅
  | q :: qs => q.roots.toFinset ∪ exceptions qs

def degreeCharge (qs : List K[X]) : ℕ := (qs.map Polynomial.natDegree).sum

theorem exception_budget (qs : List K[X]) : (exceptions qs).card ≤ degreeCharge qs := by
  induction qs with
  | nil => simp [exceptions, degreeCharge]
  | cons q qs ih =>
    have hroots : q.roots.toFinset.card ≤ q.natDegree :=
      q.roots.toFinset_card_le.trans (Polynomial.card_roots' q)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hroots ih)

theorem outside_follows_trace (t : Tree K) (x : K) (hx : x ∉ exceptions (trace t).1) :
    evaluate x t = (trace t).2 := by
  induction t with
  | leaf s => rfl
  | test q yes no iy ino =>
    by_cases hz : q = 0
    · subst q
      have hnext : x ∉ exceptions (trace yes).1 := by simpa [trace, exceptions] using hx
      simpa [trace, evaluate] using iy hnext
    · have hskip : x ∉ q.roots ∧ x ∉ exceptions (trace no).1 := by
        simpa [trace, hz, exceptions] using hx
      have he : q.eval x ≠ 0 := fun h => hskip.1 ((Polynomial.mem_roots hz).mpr h)
      simpa [trace, hz, evaluate, he] using ino hskip.2

variable [Fintype K]

def successes (t : Tree K) : Finset K := Finset.univ.filter (fun x => x ∈ evaluate x t)

theorem success_subset (t : Tree K) :
    successes t ⊆ exceptions (trace t).1 ∪ (trace t).2 := by
  intro x hx
  by_cases he : x ∈ exceptions (trace t).1
  · exact Finset.mem_union.mpr (Or.inl he)
  · have hs := (Finset.mem_filter.mp hx).2
    rw [outside_follows_trace t x he] at hs
    exact Finset.mem_union.mpr (Or.inr hs)

theorem success_card (t : Tree K) :
    (successes t).card ≤ degreeCharge (trace t).1 + (trace t).2.card :=
  (Finset.card_le_card (success_subset t)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (exception_budget _) _))

/-- The actual union accounts for repeated and overlapping roots, and allows
an arbitrary nonnegative prior without a union bound over off-trace leaves. -/
theorem weighted_bound (t : Tree K) (w : K → ℚ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x ∈ successes t, w x) ≤ ∑ x ∈ exceptions (trace t).1 ∪ (trace t).2, w x :=
  Finset.sum_le_sum_of_subset_of_nonneg (success_subset t) (fun x _ _ => hw x)

end DefaultPath
