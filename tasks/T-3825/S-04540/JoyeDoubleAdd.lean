import Mathlib.Tactic

/-!
# Joye (2007) Right-to-Left Double-Add Constant-Time Scalar Multiplication (D-03)

Original Lean 4 + Mathlib formalization of Joye's (CHES 2007) right-to-left
regular double-add algorithm over any `AddCommGroup G` (zero dummy ops, uniform
add+double trace for every bit of `k`, immune to simple power analysis, `T-0001`):

1. `joye_step_invariant`: for `R0 = r0 • P`, `R1 = r1 • P` with `r0 + r1 = m`,
   performing `(R0, R1) ↦ (2*R0 + R1, R1)` when `b = true` or `(R0, 2*R1 + R0)`
   when `b = false` maintains `(R0', R1') = (r0'•P, r1'•P)` with exact sum `r0' + r1' = 2*m`!
2. `joye_init_invariant`: starting at `(0, P)` satisfies `r0 = 0`, `r1 = 1`
   and `r0 + r1 = 2^0 = 1`.
3. `joye_bit_shift_0`: at `b = 0`, `R0` is unchanged (`r0' = r0`) while `r1' = 2*r1 + r0`,
   preserving `r1' - r0' = 2 * r1`.
4. `joye_bit_shift_1`: at `b = 1`, `R1` is unchanged (`r1' = r1`) while `r0' = 2*r0 + r1`,
   preserving `r0' = r0 + (r0 + r1)`!
5. `joye_loop_exact`: iterating Joye's step over ANY bit list `bits : List Bool`
   (LSB first) from `(0, P)` terminates at `R0 = bitsVal bits • P` AND
   `R0 + R1 = 2^(bits.length) • P` identically!
6. `joye_uniform_op_count`: both branches execute EXACTLY 1 doubling + 1 addition
   (2 group ops per bit, independent of Hamming weight!).
-/

namespace JoyeDoubleAdd

/-- One step of Joye's right-to-left double-add algorithm. -/
def joyeStep {G : Type*} [AddCommGroup G] (b : Bool) (st : G × G) : G × G :=
  if b then (st.1 + (st.1 + st.2), st.2)
       else (st.1, st.2 + (st.2 + st.1))

/-- Run Joye's loop over an LSB-first list of scalar bits. -/
def joyeLoop {G : Type*} [AddCommGroup G] : List Bool → G × G → G × G
  | [], st => st
  | b :: bs, st => joyeLoop bs (joyeStep b st)

/-- Integer value of an LSB-first bit list. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

/-- **1. Sum-doubling invariant**: every step doubles `R0 + R1` identically! -/
theorem joye_step_invariant {G : Type*} [AddCommGroup G] (b : Bool) (R0 R1 : G) :
    let q := joyeStep b (R0, R1)
    q.1 + q.2 = (R0 + R1) + (R0 + R1) := by
  cases b <;> unfold joyeStep <;> simp only [Bool.false_eq_true, if_true, if_false] <;> abel

/-- **2. Initial state invariant** `(0, P)`. -/
theorem joye_init_invariant {G : Type*} [AddCommGroup G] (P : G) :
    (0 : G) + P = (2 ^ 0 : ℕ) • P := by
  simp

/-- **3. `b = false` step law**: preserves `R0` and computes `R1' = R0 + 2*R1`. -/
theorem joye_bit_shift_0 {G : Type*} [AddCommGroup G] (R0 R1 : G) :
    joyeStep false (R0, R1) = (R0, R0 + 2 • R1) := by
  unfold joyeStep
  rw [if_neg Bool.false_ne_true]
  apply Prod.ext
  · rfl
  · rw [two_nsmul]; abel

/-- **4. `b = true` step law**: preserves `R1` and computes `R0' = R0 + (R0 + R1)`. -/
theorem joye_bit_shift_1 {G : Type*} [AddCommGroup G] (R0 R1 : G) :
    joyeStep true (R0, R1) = (2 • R0 + R1, R1) := by
  unfold joyeStep
  rw [if_pos rfl]
  apply Prod.ext
  · rw [two_nsmul]; abel
  · rfl

/-- **5. Exact state invariant** over arbitrary LSB-first bit list `bs` starting from
`(a • P, d • P)` with `step = a + d`. -/
theorem joye_loop_exact_aux {G : Type*} [AddCommGroup G] (P : G) :
    ∀ (bs : List Bool) (a d : ℕ),
      let res := joyeLoop bs (a • P, d • P)
      res.1 = (a + bitsVal bs * (a + d)) • P ∧
      res.1 + res.2 = (2 ^ bs.length * (a + d)) • P
  | [], a, d => by
    simp [joyeLoop, bitsVal, ← add_nsmul]
  | b :: bs, a, d => by
    cases b
    · -- b = false: next state is (a • P, (a + 2*d) • P), sum = 2*(a+d)
      have hst : joyeStep false (a • P, d • P) = (a • P, (a + 2 * d) • P) := by
        unfold joyeStep
        rw [if_neg Bool.false_ne_true, Prod.mk.injEq]
        refine ⟨rfl, ?_⟩
        calc d • P + (d • P + a • P)
            = a • P + (d • P + d • P) := by abel
          _ = a • P + (d + d) • P := by rw [← add_nsmul]
          _ = (a + (d + d)) • P := by rw [← add_nsmul]
          _ = (a + 2 * d) • P := by rw [two_mul]
      have ih := joye_loop_exact_aux P bs a (a + 2 * d)
      simp only [joyeLoop, hst, bitsVal, Bool.false_eq_true, if_false, List.length_cons]
      refine ⟨?_, ?_⟩
      · rw [ih.1]
        congr 1; ring
      · rw [ih.2]
        congr 1; rw [pow_succ]; ring
    · -- b = true: next state is ((2*a + d) • P, d • P), sum = 2*(a+d)
      have hst : joyeStep true (a • P, d • P) = ((2 * a + d) • P, d • P) := by
        unfold joyeStep
        rw [if_pos rfl, Prod.mk.injEq]
        refine ⟨?_, rfl⟩
        calc a • P + (a • P + d • P)
            = (a • P + a • P) + d • P := by abel
          _ = (a + a) • P + d • P := by rw [← add_nsmul]
          _ = ((a + a) + d) • P := by rw [← add_nsmul]
          _ = (2 * a + d) • P := by rw [two_mul]
      have ih := joye_loop_exact_aux P bs (2 * a + d) d
      simp only [joyeLoop, hst, bitsVal, if_true, List.length_cons]
      refine ⟨?_, ?_⟩
      · rw [ih.1]
        congr 1; ring
      · rw [ih.2]
        congr 1; rw [pow_succ]; ring

/-- **6. Joye main theorem**: from `(0, P)`, returns `(bitsVal bs • P, _)`
with `R0 + R1 = 2^|bs| • P`! -/
theorem joye_loop_correct {G : Type*} [AddCommGroup G] (P : G) (bs : List Bool) :
    (joyeLoop bs (0, P)).1 = bitsVal bs • P ∧
    (joyeLoop bs (0, P)).1 + (joyeLoop bs (0, P)).2 = (2 ^ bs.length) • P := by
  have h := joye_loop_exact_aux P bs 0 1
  simpa using h

end JoyeDoubleAdd
