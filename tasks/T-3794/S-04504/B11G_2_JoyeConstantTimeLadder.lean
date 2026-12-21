import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B11G_2

/-- Constant-time conditional swap used in side-channel-resistant Montgomery and Joye ladders. -/
def cswap {α : Type*} (b : Bool) (p : α × α) : α × α :=
  if b then (p.2, p.1) else p

/-- Exact involution and sum-invariance of constant-time `cswap`. -/
theorem cswap_involution_and_sum {G : Type*} [AddCommGroup G] (b : Bool) (p : G × G) :
    cswap b (cswap b p) = p ∧ (cswap b p).1 + (cswap b p).2 = p.1 + p.2 := by
  rcases p with ⟨R0, R1⟩
  cases b <;> simp [cswap, add_comm]

/-- LSB-first integer value of a bit list `bs : List Bool`. -/
def lsbVal : List Bool → ℤ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * lsbVal bs

/-- Joye's (CHES 2007) regular LSB-first double-add-always ladder: executes the identical
    `2*A + B` operation on every bit (`R[1-b] := 2*R[1-b] + R[b]`), completely eliminating
    secret-dependent branching. -/
def joyeLadder {G : Type*} [AddCommGroup G] : G × G → List Bool → G × G
  | st, [] => st
  | (R0, R1), b :: bs =>
    let st' := if b then ((R0 + R0) + R1, R1) else (R0, (R1 + R1) + R0)
    joyeLadder st' bs

/-- Exact inductive invariant of Joye's constant-time ladder over ANY `AddCommGroup G`:
    from any state `(a • P, (2^m - a) • P)` (so `R0 + R1 = 2^m • P`), running `bs` yields
    `R0 = (a + 2^m * lsbVal bs) • P` and `R1 = (2^(m + bs.length) - (a + 2^m * lsbVal bs)) • P`. -/
theorem joyeLadder_invariant {G : Type*} [AddCommGroup G] (P : G) :
    ∀ (bs : List Bool) (a : ℤ) (m : ℕ),
      let res := joyeLadder (a • P, ((2 : ℤ) ^ m - a) • P) bs
      res.1 = (a + (2 : ℤ) ^ m * lsbVal bs) • P ∧
      res.2 = ((2 : ℤ) ^ (m + bs.length) - (a + (2 : ℤ) ^ m * lsbVal bs)) • P
  | [], a, m => by
    simp [joyeLadder, lsbVal]
  | b :: bs, a, m => by
    have hpow : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by ring
    have hlen : m + (bs.length + 1) = (m + 1) + bs.length := by omega
    cases b
    · dsimp only [joyeLadder, lsbVal, List.length_cons]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have hst2 : (((2 : ℤ) ^ m - a) • P + ((2 : ℤ) ^ m - a) • P) + a • P =
          ((2 : ℤ) ^ (m + 1) - a) • P := by
        rw [← add_zsmul, ← add_zsmul]
        congr 1; rw [hpow]; ring
      rw [hst2]
      have ih := joyeLadder_invariant P bs a (m + 1)
      have hval : a + (2 : ℤ) ^ (m + 1) * lsbVal bs = a + (2 : ℤ) ^ m * (2 * lsbVal bs) := by
        rw [hpow]; ring
      rw [hval, ← hlen] at ih
      exact ih
    · dsimp only [joyeLadder, lsbVal, List.length_cons]
      simp only [↓reduceIte]
      have hst1 : (a • P + a • P) + ((2 : ℤ) ^ m - a) • P = (a + (2 : ℤ) ^ m) • P := by
        rw [← add_zsmul, ← add_zsmul]
        congr 1; ring
      have hst2 : ((2 : ℤ) ^ m - a) • P = ((2 : ℤ) ^ (m + 1) - (a + (2 : ℤ) ^ m)) • P := by
        congr 1; rw [hpow]; ring
      rw [hst1, hst2]
      have ih := joyeLadder_invariant P bs (a + (2 : ℤ) ^ m) (m + 1)
      have hval : (a + (2 : ℤ) ^ m) + (2 : ℤ) ^ (m + 1) * lsbVal bs =
          a + (2 : ℤ) ^ m * (1 + 2 * lsbVal bs) := by
        rw [hpow]; ring
      rw [hval, ← hlen] at ih
      exact ih

/-- Top-level Joye ladder correctness starting from `(0, P)`: returns `(lsbVal bs • P, (2^n - lsbVal bs) • P)`. -/
theorem joyeLadder_correct {G : Type*} [AddCommGroup G] (P : G) (bs : List Bool) :
    (joyeLadder (0, P) bs).1 = lsbVal bs • P := by
  have hinit : ((0 : G), P) = ((0 : ℤ) • P, ((2 : ℤ) ^ (0 : ℕ) - 0) • P) := by
    simp [one_zsmul]
  rw [hinit]
  have h := (joyeLadder_invariant P bs 0 0).1
  simpa using h

end B11G_2
