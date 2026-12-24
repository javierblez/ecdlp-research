import Mathlib

namespace ECDLP.R979.Barrier

variable {r : ℕ} [hr : Fact (Nat.Prime r)]

/-- In the prime field `ZMod r`, for every nonzero `d` the auxiliary equation
`d * A = 1` has the unique valid solution `A = d⁻¹`. -/
theorem aux_unique {d : ZMod r} (hd : d ≠ 0) :
    ∃! A : ZMod r, d * A = 1 := by
  refine ⟨d⁻¹, mul_inv_cancel₀ hd, ?_⟩
  intro A hA
  calc A = 1 * A := by rw [one_mul]
    _ = (d⁻¹ * d) * A := by rw [inv_mul_cancel₀ hd]
    _ = d⁻¹ * (d * A) := by ring
    _ = d⁻¹ * 1 := by rw [hA]
    _ = d⁻¹ := by rw [mul_one]

/-- Forward and backward directions of the auxiliary-generation reduction:
the valid auxiliary `A` for `(P = 1, Q = d)` is exactly `d⁻¹`, so knowing `d`
gives `A` immediately and knowing a valid `A` gives `d = A⁻¹`. -/
theorem aux_generation_is_dlog {d A : ZMod r} (hd : d ≠ 0) :
    d * A = 1 ↔ A = d⁻¹ := by
  constructor
  · intro h
    calc A = 1 * A := by rw [one_mul]
      _ = (d⁻¹ * d) * A := by rw [inv_mul_cancel₀ hd]
      _ = d⁻¹ * (d * A) := by ring
      _ = d⁻¹ * 1 := by rw [h]
      _ = d⁻¹ := by rw [mul_one]
  · intro h
    rw [h, mul_inv_cancel₀ hd]

/-- The inverse formulation: from a valid auxiliary `A` one recovers the
discrete log `d` as the unique `x` with `x * A = 1`, namely `d = A⁻¹`. -/
theorem aux_generation_recover_dlog {d A : ZMod r} (hd : d ≠ 0) :
    d * A = 1 ↔ d = A⁻¹ := by
  have h := aux_generation_is_dlog (d := d) (A := A) hd
  constructor
  · intro hprod
    rw [h.mp hprod]
    simp
  · intro hdA
    have hA : A ≠ 0 := by
      intro hA0
      apply hd
      rw [hdA, hA0, inv_zero]
    rw [hdA, inv_mul_cancel₀ hA]

/-- A black-box auxiliary generator `AuxGen P Q` returning the valid auxiliary
for every `d ≠ 0` yields a discrete-log solver at the same query cost plus one
field inversion (`O(1)`). -/
def dlogFromAux (AuxGen : ZMod r → ZMod r → ZMod r) : ZMod r → ZMod r :=
  fun d => (AuxGen 1 d)⁻¹

theorem auxgen_reduces_to_dlog
    (AuxGen : ZMod r → ZMod r → ZMod r)
    (hAux : ∀ d : ZMod r, d ≠ 0 → d * AuxGen 1 d = 1) :
    ∀ d : ZMod r, d ≠ 0 → dlogFromAux AuxGen d = d := by
  intro d hd
  have hspec : AuxGen 1 d = d⁻¹ :=
    (aux_generation_is_dlog (d := d) (A := AuxGen 1 d) hd).mp (hAux d hd)
  dsimp [dlogFromAux]
  rw [hspec, inv_inv]

/-- Equivalently, any output different from `d⁻¹` fails the auxiliary
validity equation. -/
theorem auxgen_wrong_output_invalid {d A : ZMod r} (hd : d ≠ 0)
    (hne : A ≠ d⁻¹) : d * A ≠ 1 := by
  intro hprod
  exact hne ((aux_generation_is_dlog (d := d) (A := A) hd).mp hprod)

/-- Self-reducibility corollary: uniformly shifting the instance by
`Q' = Q + t * P` shifts every discrete log by `t`, with unique new log
`n' = n + t`, and the inverse shift `n = n' - t` recovers `n`. -/
theorem self_reducible (n t : ZMod r) :
    let n' : ZMod r := n + t
    n' - t = n ∧ (∀ m : ZMod r, m + t = n' → m = n) := by
  intro n'
  dsimp only [n']
  constructor
  · ring
  · intro m hm
    have hsub := congrArg (fun x : ZMod r => x - t) hm
    simpa [sub_eq_add_neg, add_assoc] using hsub

/-- Unique shifted log form of self-reducibility. -/
theorem self_reducible_unique (n t : ZMod r) :
    ∃! n' : ZMod r, n' = n + t :=
  ⟨n + t, rfl, fun _ hm => hm⟩

end ECDLP.R979.Barrier
