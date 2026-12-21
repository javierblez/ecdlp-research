import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B07A_1

/-- Single MSB-first Montgomery ladder step on `(R0, R1)`. -/
def montStep {G : Type*} [AddCommGroup G] (st : G × G) (b : Bool) : G × G :=
  if b then (st.1 + st.2, st.2 + st.2) else (st.1 + st.1, st.1 + st.2)

/-- MSB-first binary evaluation with accumulator `acc`. -/
def bitsValAcc (acc : ℤ) : List Bool → ℤ
  | [] => acc
  | b :: bs => bitsValAcc (2 * acc + if b then 1 else 0) bs

def montLadderAcc {G : Type*} [AddCommGroup G] (st : G × G) : List Bool → G × G
  | [] => st
  | b :: bs => montLadderAcc (montStep st b) bs

/-- Single-step invariant: if `(R0, R1) = (k•P, (k+1)•P)`, then `montStep (R0, R1) b` equals
    `((2k + b)•P, (2k + b + 1)•P)`. -/
theorem montStep_invariant {G : Type*} [AddCommGroup G] (P : G) (k : ℤ) (b : Bool) :
    montStep (k • P, (k + 1) • P) b =
      ((2 * k + if b then 1 else 0) • P, ((2 * k + if b then 1 else 0) + 1) • P) := by
  cases b
  · simp only [montStep, Bool.false_eq_true, ↓reduceIte, add_zero, Prod.mk.injEq]
    constructor
    · rw [← add_zsmul]; congr 1; ring
    · rw [← add_zsmul]; congr 1; ring
  · simp only [montStep, ↓reduceIte, Prod.mk.injEq]
    constructor
    · rw [← add_zsmul]; congr 1; ring
    · rw [← add_zsmul]; congr 1; ring

/-- Full inductive correctness of the Montgomery ladder for arbitrary MSB-first bitstrings. -/
theorem montLadderAcc_correct {G : Type*} [AddCommGroup G] (P : G) :
    ∀ (bs : List Bool) (k : ℤ),
      montLadderAcc (k • P, (k + 1) • P) bs =
        (bitsValAcc k bs • P, (bitsValAcc k bs + 1) • P)
  | [], k => rfl
  | b :: bs, k => by
    simp only [montLadderAcc, bitsValAcc]
    rw [montStep_invariant P k b]
    exact montLadderAcc_correct P bs (2 * k + if b then 1 else 0)

/-- Corollary from initial state `(0, P)`: computes `(val(bs) • P, (val(bs) + 1) • P)` with `R1 - R0 = P`. -/
theorem montLadder_correct {G : Type*} [AddCommGroup G] (P : G) (bs : List Bool) :
    let res := montLadderAcc (0, P) bs
    res.1 = bitsValAcc 0 bs • P ∧ res.2 - res.1 = P := by
  have hinit : (0 : G) = (0 : ℤ) • P := by rw [zero_zsmul]
  have hinit1 : P = ((0 : ℤ) + 1) • P := by simp
  have h := montLadderAcc_correct P bs 0
  rw [← hinit, ← hinit1] at h
  dsimp only
  rw [h]
  refine ⟨rfl, ?_⟩
  rw [add_zsmul, one_zsmul, add_sub_cancel_left]

end B07A_1
