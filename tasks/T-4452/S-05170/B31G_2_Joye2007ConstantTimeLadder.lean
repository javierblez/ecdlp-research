import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B31G_2

def evalLSB : List Bool → ℤ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * evalLSB bs

/-- Joye (CHES 2007) uniform single-step update: EVERY bit performs exactly one `2*A + B`! -/
def joyeStep {G : Type*} [AddCommGroup G] (st : G × G) (b : Bool) : G × G :=
  if b then ((2 : ℤ) • st.1 + st.2, st.2) else (st.1, (2 : ℤ) • st.2 + st.1)

def joyeLadder {G : Type*} [AddCommGroup G] (st : G × G) (bits : List Bool) : G × G :=
  bits.foldl joyeStep st

private lemma evalLSB_append (bs : List Bool) (b : Bool) :
    evalLSB (bs ++ [b]) = evalLSB bs + (if b then 1 else 0) * 2 ^ bs.length := by
  induction bs with
  | nil => simp [evalLSB]
  | cons a t ih =>
    simp only [List.cons_append, evalLSB, List.length_cons, ih, pow_succ]
    ring

private lemma list_snoc_ind {α : Type*} {P : List α → Prop}
    (h0 : P []) (hsnoc : ∀ l x, P l → P (l ++ [x])) : ∀ l, P l := by
  intro l
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact h0
  | cons x xs ih =>
    simp only [List.reverse_cons]
    exact hsnoc xs.reverse x ih

private lemma joye_inv {G : Type*} [AddCommGroup G] (P : G) (bits : List Bool) :
    joyeLadder (0, P) bits = (evalLSB bits • P, ((2 : ℤ) ^ bits.length - evalLSB bits) • P) := by
  refine list_snoc_ind (P := fun bs =>
      joyeLadder (0, P) bs = (evalLSB bs • P, ((2 : ℤ) ^ bs.length - evalLSB bs) • P)) ?_ ?_ bits
  · simp [joyeLadder, evalLSB]
  · intro bs b ih
    unfold joyeLadder at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    rw [evalLSB_append, List.length_append, List.length_singleton]
    unfold joyeStep; dsimp only
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
      refine Prod.ext rfl ?_
      dsimp only
      have h1 : (2 : ℤ) • ((2 : ℤ) ^ bs.length - evalLSB bs) • P + evalLSB bs • P =
          (2 * ((2 : ℤ) ^ bs.length - evalLSB bs) + evalLSB bs) • P := by
        rw [← mul_zsmul, ← add_zsmul]
      rw [h1]; congr 1; rw [pow_succ]; ring
    · simp only [↓reduceIte, one_mul]
      refine Prod.ext ?_ ?_
      · dsimp only
        have h1 : (2 : ℤ) • (evalLSB bs • P) + ((2 : ℤ) ^ bs.length - evalLSB bs) • P =
            (2 * evalLSB bs + ((2 : ℤ) ^ bs.length - evalLSB bs)) • P := by
          rw [← mul_zsmul, ← add_zsmul]
        rw [h1]; congr 1; ring
      · dsimp only
        congr 1; rw [pow_succ]; ring

/-- Joye (CHES 2007) Constant-Time Right-to-Left Double-Add Ladder Correctness & Sum-Conservation
    Theorem over ANY `AddCommGroup G` and arbitrary LSB-first `bits : List Bool`. -/
theorem joye2007_constant_time_ladder {G : Type*} [AddCommGroup G] (P : G) (bits : List Bool) :
    let (R0, R1) := joyeLadder (0, P) bits
    (R0 = evalLSB bits • P) ∧
    (R1 = ((2 : ℤ) ^ bits.length - evalLSB bits) • P) ∧
    (R0 + R1 = ((2 : ℤ) ^ bits.length) • P) := by
  have h := joye_inv P bits
  rw [h]; dsimp only
  refine ⟨rfl, rfl, ?_⟩
  rw [← add_zsmul]; congr 1; ring

end B31G_2
