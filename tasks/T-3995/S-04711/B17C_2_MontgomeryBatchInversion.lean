import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B17C_2

/-- Montgomery's simultaneous batch inversion pass:
    accumulates prefix product `acc` going forward, computes ONE single field inversion `acc⁻¹`
    at the empty tail `[]`, and unwinds backward recovering every individual inverse `x⁻¹`
    using multiplications only (`inv_x = acc * tail_inv`, `prev_inv = x * tail_inv`). -/
def batchInvAux {F : Type*} [Field F] (acc : F) : List F → F × List F
  | [] => (acc⁻¹, [])
  | x :: xs =>
      let res := batchInvAux (acc * x) xs
      (x * res.1, (acc * res.1) :: res.2)

/-- Top-level Montgomery batch inversion starting from accumulator `1`. -/
def batchInv {F : Type*} [Field F] (xs : List F) : List F :=
  (batchInvAux 1 xs).2

/-- Exact inductive invariant of Montgomery's simultaneous batch inversion pass over ANY field `F`:
    if `acc ≠ 0` and every `x ∈ xs` is nonzero, then `batchInvAux acc xs` returns BOTH
    `acc⁻¹` as its unwound scalar AND `xs.map (·⁻¹)` as its output list! -/
theorem batchInvAux_correct {F : Type*} [Field F] :
    ∀ (xs : List F) (acc : F), acc ≠ 0 → (∀ x ∈ xs, x ≠ 0) →
      batchInvAux acc xs = (acc⁻¹, xs.map (·⁻¹))
  | [], acc, _, _ => rfl
  | x :: xs, acc, hacc, hxs => by
      have hx : x ≠ 0 := hxs x (List.mem_cons_self ..)
      have hxs' : ∀ y ∈ xs, y ≠ 0 := fun y hy => hxs y (List.mem_cons_of_mem x hy)
      have hmul : acc * x ≠ 0 := mul_ne_zero hacc hx
      have ih := batchInvAux_correct xs (acc * x) hmul hxs'
      simp only [batchInvAux, ih, List.map_cons]
      have h1 : x * (acc * x)⁻¹ = acc⁻¹ := by
        rw [mul_inv, mul_comm x, mul_assoc, inv_mul_cancel₀ hx, mul_one]
      have h2 : acc * (acc * x)⁻¹ = x⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hacc, one_mul]
      rw [h1, h2]

/-- Montgomery's simultaneous batch inversion theorem over ANY field `F`:
    for ANY list `xs : List F` of nonzero field elements, `batchInv xs` computes `xs.map (·⁻¹)`
    using exactly ONE field inversion. -/
theorem montgomery_batch_inv_correct {F : Type*} [Field F] (xs : List F)
    (hxs : ∀ x ∈ xs, x ≠ 0) :
    batchInv xs = xs.map (·⁻¹) := by
  unfold batchInv
  rw [batchInvAux_correct xs 1 one_ne_zero hxs]

end B17C_2
