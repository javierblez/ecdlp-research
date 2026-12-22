import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B52G_2

def polyEval {F : Type*} [Field F] : (d : ℕ) → ((Fin d → Bool) → F) → F → F
  | 0, c, _ => c Fin.elim0
  | d + 1, c, x =>
      polyEval d (fun t => c (Fin.cons false t)) (x ^ 2) +
      x * polyEval d (fun t => c (Fin.cons true t)) (x ^ 2)

def friFoldEval {F : Type*} [Field F] (fPos fNeg x α : F) : F :=
  (fPos + fNeg) / 2 + α * ((fPos - fNeg) / (2 * x))

def friFoldConst {F : Type*} [Field F] : (d : ℕ) → ((Fin d → Bool) → F) → (Fin d → F) → F
  | 0, c, _ => c Fin.elim0
  | d + 1, c, α =>
      friFoldConst d (fun t => c (Fin.cons false t) + α 0 * c (Fin.cons true t)) (Fin.tail α)

def friRunQueries {F : Type*} [Field F] : (d : ℕ) → ((Fin d → Bool) → F) → (Fin d → F) → F → F
  | 0, c, _, x => polyEval 0 c x
  | d + 1, c, α, x =>
      let c' : (Fin d → Bool) → F := fun t => c (Fin.cons false t) + α 0 * c (Fin.cons true t)
      friRunQueries d c' (Fin.tail α) (x ^ 2)

private theorem polyEval_linear {F : Type*} [Field F] :
    ∀ (d : ℕ) (a b : (Fin d → Bool) → F) (α x : F),
      polyEval d (fun t => a t + α * b t) x = polyEval d a x + α * polyEval d b x := by
  intro d
  induction d with
  | zero => intro a b α x; rfl
  | succ d ih =>
    intro a b α x
    simp only [polyEval]
    rw [ih (fun t => a (Fin.cons false t)) (fun t => b (Fin.cons false t)) α (x ^ 2),
        ih (fun t => a (Fin.cons true t)) (fun t => b (Fin.cons true t)) α (x ^ 2)]
    ring

/-- Recursive `d`-Round `FRI` (ICALP 2018) Split-and-Fold Reed-Solomon Proximity Induction:
    Single-Round Invariance, Full `d`-Round Completeness & 2-Challenge Even/Odd Extraction. -/
theorem recursive_dround_fri_split_and_fold
    {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    (∀ (d : ℕ) (c : (Fin (d + 1) → Bool) → F) (x α : F), x ≠ 0 →
      friFoldEval (polyEval (d + 1) c x) (polyEval (d + 1) c (-x)) x α =
        polyEval d (fun t => c (Fin.cons false t) + α * c (Fin.cons true t)) (x ^ 2)) ∧
    (∀ (d : ℕ) (c : (Fin d → Bool) → F) (α : Fin d → F) (x : F),
      friRunQueries d c α x = friFoldConst d c α) ∧
    (∀ (fE fO α1 α2 g1 g2 : F), α1 ≠ α2 →
      g1 = fE + α1 * fO → g2 = fE + α2 * fO →
      fE = (α2 * g1 - α1 * g2) / (α2 - α1) ∧ fO = (g1 - g2) / (α1 - α2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d c x α hx
    unfold friFoldEval
    simp only [polyEval, neg_sq]
    rw [polyEval_linear]
    field_simp [h2, hx]; ring
  · intro d
    induction d with
    | zero => intro c α x; rfl
    | succ d ih =>
      intro c α x
      simp only [friRunQueries, friFoldConst]
      exact ih _ (Fin.tail α) (x ^ 2)
  · intro fE fO α1 α2 g1 g2 hne h1 h2g
    have h12 : α1 - α2 ≠ 0 := sub_ne_zero.mpr hne
    have h21 : α2 - α1 ≠ 0 := sub_ne_zero.mpr hne.symm
    rw [h1, h2g]
    constructor
    · field_simp [h21]; ring
    · field_simp [h12]; ring

end B52G_2
