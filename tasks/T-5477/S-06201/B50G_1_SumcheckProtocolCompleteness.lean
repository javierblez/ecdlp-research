import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

namespace B50G_1

def cubeSum {R : Type*} [CommRing R] : (d : ℕ) → ((Fin d → R) → R) → R
  | 0, f => f Fin.elim0
  | d + 1, f =>
      cubeSum d (fun tail => f (Fin.cons 0 tail)) +
      cubeSum d (fun tail => f (Fin.cons 1 tail))

def roundPoly {R : Type*} [CommRing R] {d : ℕ} (f : (Fin (d + 1) → R) → R) (t : R) : R :=
  cubeSum d (fun tail => f (Fin.cons t tail))

def sumcheckValid {R : Type*} [CommRing R] :
    (d : ℕ) → ((Fin d → R) → R) → R → (Fin d → R) → Prop
  | 0, f, claim, _ => claim = f Fin.elim0
  | d + 1, f, claim, r =>
      roundPoly f 0 + roundPoly f 1 = claim ∧
      sumcheckValid d (fun tail => f (Fin.cons (r 0) tail)) (roundPoly f (r 0)) (Fin.tail r)

private theorem fin_cons_tail_eq {R : Type*} {d : ℕ} (r : Fin (d + 1) → R) :
    Fin.cons (r 0) (Fin.tail r) = r := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

/-- LFKN (JACM 1992) / HyperPlonk Multi-Round Boolean-Hypercube Sumcheck Protocol:
    Single-Round Folding, Linearity & Exact `d`-Round Recursive Completeness over ANY `CommRing R`. -/
theorem sumcheck_protocol_completeness {R : Type*} [CommRing R] :
    (∀ (d : ℕ) (f : (Fin (d + 1) → R) → R), roundPoly f 0 + roundPoly f 1 = cubeSum (d + 1) f) ∧
    (∀ (d : ℕ) (a b : R) (f g : (Fin d → R) → R),
      cubeSum d (fun x => a * f x + b * g x) = a * cubeSum d f + b * cubeSum d g) ∧
    (∀ (d : ℕ) (f : (Fin d → R) → R) (r : Fin d → R),
      sumcheckValid d f (cubeSum d f) r) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro d a b
    induction d with
    | zero => intro f g; rfl
    | succ d ih =>
      intro f g
      simp only [cubeSum]
      rw [ih (fun tail => f (Fin.cons 0 tail)) (fun tail => g (Fin.cons 0 tail)),
          ih (fun tail => f (Fin.cons 1 tail)) (fun tail => g (Fin.cons 1 tail))]
      ring
  · intro d
    induction d with
    | zero => intro f r; rfl
    | succ d ih =>
      intro f r
      exact ⟨rfl, ih (fun tail => f (Fin.cons (r 0) tail)) (Fin.tail r)⟩

def finalClaim {R : Type*} [CommRing R] : (k : ℕ) → ((Fin k → R) → R) → (Fin k → R) → R
  | 0, g, _ => cubeSum 0 g
  | k + 1, g, rv => finalClaim k (fun tail => g (Fin.cons (rv 0) tail)) (Fin.tail rv)

/-- Final Oracle Consistency: After `d` honest Sumcheck rounds with challenge vector `r : Fin d → R`,
    the final folded claim equals the exact multivariate evaluation `f r`. -/
theorem sumcheck_final_claim_eq_eval {R : Type*} [CommRing R] :
    ∀ (d : ℕ) (f : (Fin d → R) → R) (r : Fin d → R),
      finalClaim d f r = f r := by
  intro d
  induction d with
  | zero =>
    intro f r
    have hr : r = Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [hr]; rfl
  | succ d ih =>
    intro f r
    simp only [finalClaim]
    rw [ih (fun tail => f (Fin.cons (r 0) tail)) (Fin.tail r), fin_cons_tail_eq r]

end B50G_1
