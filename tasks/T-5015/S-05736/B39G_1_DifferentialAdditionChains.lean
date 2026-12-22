import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B39G_1

def montStep {G : Type*} [AddCommGroup G] (st : G × G) (b : Bool) : G × G :=
  if b then (st.1 + st.2, st.2 + st.2) else (st.1 + st.1, st.1 + st.2)

def evalBits (acc : ℕ) : List Bool → ℕ
  | [] => acc
  | b :: bs => evalBits (2 * acc + if b then 1 else 0) bs

def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def pracFibLoop {G : Type*} [AddCommGroup G] (P : G) : ℕ → G × G × G
  | 0 => (P, P, 0)
  | n + 1 =>
    let (A, B, _) := pracFibLoop P n
    (A + B, A, B)

/-- Montgomery Differential-Addition Ladder (`R1 - R0 = P`) & Montgomery PRAC Fibonacci Differential
    Addition Chain (`A - B = D`, `F_{n+2}•P`) Exact Invariants Theorem over ANY `AddCommGroup G`. -/
theorem differential_addition_chains_invariants {G : Type*} [AddCommGroup G] (P : G) :
    (∀ (bs : List Bool) (k : ℕ),
      let res := bs.foldl montStep ((k : ℤ) • P, ((k + 1 : ℕ) : ℤ) • P)
      res = ((evalBits k bs : ℤ) • P, ((evalBits k bs + 1 : ℕ) : ℤ) • P) ∧ res.2 - res.1 = P) ∧
    (∀ n : ℕ,
      let (A, B, D) := pracFibLoop P n
      (A, B, D) = ((fib (n + 2) : ℤ) • P, (fib (n + 1) : ℤ) • P, (fib n : ℤ) • P) ∧ A - B = D) := by
  have hmont : ∀ (bs : List Bool) (k : ℕ),
      bs.foldl montStep ((k : ℤ) • P, ((k + 1 : ℕ) : ℤ) • P) =
      ((evalBits k bs : ℤ) • P, ((evalBits k bs + 1 : ℕ) : ℤ) • P) := by
    intro bs
    induction bs with
    | nil => intro k; rfl
    | cons b tl ih =>
      intro k
      simp only [List.foldl_cons, evalBits]
      cases b
      · simp only [montStep, Bool.false_eq_true, ↓reduceIte, add_zero]
        have h1 : (k : ℤ) • P + (k : ℤ) • P = ((2 * k : ℕ) : ℤ) • P := by
          rw [← add_zsmul]; congr 1; push_cast; ring
        have h2 : (k : ℤ) • P + ((k + 1 : ℕ) : ℤ) • P = ((2 * k + 1 : ℕ) : ℤ) • P := by
          rw [← add_zsmul]; congr 1; push_cast; ring
        rw [h1, h2]
        exact ih (2 * k)
      · simp only [montStep, ↓reduceIte]
        have h1 : (k : ℤ) • P + ((k + 1 : ℕ) : ℤ) • P = ((2 * k + 1 : ℕ) : ℤ) • P := by
          rw [← add_zsmul]; congr 1; push_cast; ring
        have h2 : ((k + 1 : ℕ) : ℤ) • P + ((k + 1 : ℕ) : ℤ) • P = ((2 * k + 1 + 1 : ℕ) : ℤ) • P := by
          rw [← add_zsmul]; congr 1; push_cast; ring
        rw [h1, h2]
        exact ih (2 * k + 1)
  have hfib : ∀ n : ℕ,
      pracFibLoop P n = ((fib (n + 2) : ℤ) • P, (fib (n + 1) : ℤ) • P, (fib n : ℤ) • P) := by
    intro n
    induction n with
    | zero => simp [pracFibLoop, fib]
    | succ m ih =>
      unfold pracFibLoop
      rw [ih]; dsimp only
      apply Prod.ext
      · have hf : fib (m + 3) = fib (m + 2) + fib (m + 1) := rfl
        rw [hf, Nat.cast_add, add_zsmul]
      · rfl
  constructor
  · intro bs k
    dsimp only
    rw [hmont bs k]
    refine ⟨rfl, ?_⟩
    push_cast
    rw [add_zsmul, one_zsmul]; abel
  · intro n
    dsimp only
    rw [hfib n]
    refine ⟨rfl, ?_⟩
    have hf : fib (n + 2) = fib (n + 1) + fib n := rfl
    rw [hf, Nat.cast_add, add_zsmul, add_sub_cancel_left]

end B39G_1
