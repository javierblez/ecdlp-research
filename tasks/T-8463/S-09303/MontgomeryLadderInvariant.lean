import Mathlib.Tactic

namespace ECDLP.R373

/-- MSB-first binary evaluation with accumulator `acc`. -/
def evalBitsAux (acc : ℕ) : List Bool → ℕ
  | [] => acc
  | b :: bs => evalBitsAux (2 * acc + if b then 1 else 0) bs

/-- MSB-first binary evaluation of `bits : List Bool`. -/
def evalBits (bits : List Bool) : ℕ :=
  evalBitsAux 0 bits

/-- One Montgomery ladder scalar step on `(R0, R1)`. -/
def ladderStep (state : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  if b then (state.1 + state.2, 2 * state.2)
  else (2 * state.1, state.1 + state.2)

/-- Run the Montgomery ladder over `bits : List Bool` from initial state `state`. -/
def ladderRun (state : ℕ × ℕ) : List Bool → ℕ × ℕ
  | [] => state
  | b :: bs => ladderRun (ladderStep state b) bs

/-- Constant-time conditional swap used in RFC 7748 X25519. -/
def cswap {α : Type*} (b : Bool) (p : α × α) : α × α :=
  if b then (p.2, p.1) else p

/-- Single unconditional `(xDBL, xADD)` step `(r0, r1) ↦ (2 * r0, r0 + r1)` used inside `cswap`. -/
def xdblXaddStep (state : ℕ × ℕ) : ℕ × ℕ :=
  (2 * state.1, state.1 + state.2)

/-- Constant-time `cswap` sandwich equals `ladderStep` identically for every `b : Bool`. -/
theorem cswap_step_eq_ladderStep (state : ℕ × ℕ) (b : Bool) :
    cswap b (xdblXaddStep (cswap b state)) = ladderStep state b := by
  cases b with
  | false => rfl
  | true =>
    dsimp only [cswap, xdblXaddStep, ladderStep]
    simp only [↓reduceIte]
    apply Prod.ext
    · exact Nat.add_comm state.2 state.1
    · rfl

/-- Generalized inductive Montgomery ladder invariant: starting from `(k, k + 1)` preserves
    `R1 = R0 + 1` at every step and terminates at `(evalBitsAux k bits, evalBitsAux k bits + 1)`. -/
theorem ladderRun_invariant (bits : List Bool) (k : ℕ) :
    ladderRun (k, k + 1) bits = (evalBitsAux k bits, evalBitsAux k bits + 1) := by
  induction bits generalizing k with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      dsimp only [ladderRun, ladderStep, evalBitsAux]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have h1 : k + (k + 1) = 2 * k + 1 := by omega
      rw [h1]
      exact ih (2 * k)
    | true =>
      dsimp only [ladderRun, ladderStep, evalBitsAux]
      simp only [↓reduceIte]
      have h1 : k + (k + 1) = 2 * k + 1 := by omega
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, h2]
      exact ih (2 * k + 1)

/-- Main theorem `ECDLP.R373.H3`: running the Montgomery ladder from `(0, 1)` over
    `bits : List Bool` terminates at `(evalBits bits, evalBits bits + 1)`. -/
theorem H3 (bits : List Bool) :
    ladderRun (0, 1) bits = (evalBits bits, evalBits bits + 1) :=
  ladderRun_invariant bits 0

/-- Corollary: `R1 = R0 + 1` at termination for every bit string `bits`. -/
theorem H3_diff_one (bits : List Bool) :
    (ladderRun (0, 1) bits).2 = (ladderRun (0, 1) bits).1 + 1 := by
  rw [H3]

/-- Group-level Montgomery ladder step over any `AddCommGroup G`. -/
def ladderStepGroup {G : Type*} [AddCommGroup G] (state : G × G) (b : Bool) : G × G :=
  if b then (state.1 + state.2, state.2 + state.2)
  else (state.1 + state.1, state.1 + state.2)

/-- Group-level Montgomery ladder run over `bits : List Bool`. -/
def ladderRunGroup {G : Type*} [AddCommGroup G] (state : G × G) : List Bool → G × G
  | [] => state
  | b :: bs => ladderRunGroup (ladderStepGroup state b) bs

/-- Generalized `AddCommGroup` lift: starting from `(k • P, (k + 1) • P)` terminates at
    `(evalBitsAux k bits • P, (evalBitsAux k bits + 1) • P)` and preserves `R1 - R0 = P`. -/
theorem ladderRunGroup_invariant {G : Type*} [AddCommGroup G] (P : G)
    (bits : List Bool) (k : ℕ) :
    ladderRunGroup (k • P, (k + 1) • P) bits =
      (evalBitsAux k bits • P, (evalBitsAux k bits + 1) • P) := by
  induction bits generalizing k with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      dsimp only [ladderRunGroup, ladderStepGroup, evalBitsAux]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have h1 : k • P + k • P = (2 * k) • P := by
        rw [← add_nsmul, two_mul]
      have h2 : k • P + (k + 1) • P = (2 * k + 1) • P := by
        rw [← add_nsmul]
        congr 1
        omega
      rw [h1, h2]
      exact ih (2 * k)
    | true =>
      dsimp only [ladderRunGroup, ladderStepGroup, evalBitsAux]
      simp only [↓reduceIte]
      have h1 : k • P + (k + 1) • P = (2 * k + 1) • P := by
        rw [← add_nsmul]
        congr 1
        omega
      have h2 : (k + 1) • P + (k + 1) • P = (2 * k + 1 + 1) • P := by
        rw [← add_nsmul]
        congr 1
        omega
      rw [h1, h2]
      exact ih (2 * k + 1)

/-- Group-level `ECDLP.R373.H3`: starting from `(0, P)` terminates at
    `(evalBits bits • P, (evalBits bits + 1) • P)` with `R1 - R0 = P`. -/
theorem H3_group {G : Type*} [AddCommGroup G] (P : G) (bits : List Bool) :
    ladderRunGroup (0, P) bits = (evalBits bits • P, (evalBits bits + 1) • P) ∧
    (ladderRunGroup (0, P) bits).2 - (ladderRunGroup (0, P) bits).1 = P := by
  have h := ladderRunGroup_invariant P bits 0
  simp only [zero_nsmul, zero_add, one_nsmul] at h
  refine ⟨h, ?_⟩
  rw [h]
  dsimp only [evalBits]
  rw [add_nsmul, one_nsmul, add_sub_cancel_left]

end ECDLP.R373
