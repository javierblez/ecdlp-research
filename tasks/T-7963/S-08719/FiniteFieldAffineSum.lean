import Mathlib

namespace FiniteFieldAffineSum

/-- Sum over all elements is invariant under translation. -/
theorem sum_comp_add {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (f : ZMod p → M) (b : ZMod p) :
    (∑ x : ZMod p, f (x + b)) = ∑ x : ZMod p, f x := by
  have hbij : Function.Bijective (fun x : ZMod p => x + b) := by
    apply Finite.injective_iff_bijective.mp
    intro x y h
    exact add_right_cancel h
  exact Fintype.sum_bijective (fun x : ZMod p => x + b) hbij
    (fun x => f (x + b)) f (fun _ => rfl)

/-- Sum over all elements is invariant under multiplication by a nonzero scalar. -/
theorem sum_comp_mul {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (f : ZMod p → M) {c : ZMod p} (hc : c ≠ 0) :
    (∑ x : ZMod p, f (c * x)) = ∑ x : ZMod p, f x := by
  have hbij : Function.Bijective (fun x : ZMod p => c * x) := by
    apply Finite.injective_iff_bijective.mp
    intro x y h
    exact mul_left_cancel₀ hc h
  exact Fintype.sum_bijective (fun x : ZMod p => c * x) hbij
    (fun x => f (c * x)) f (fun _ => rfl)

/-- Sum over all elements is invariant under every affine permutation `x ↦ c*x + b`. -/
theorem sum_comp_affine {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (f : ZMod p → M) {c b : ZMod p} (hc : c ≠ 0) :
    (∑ x : ZMod p, f (c * x + b)) = ∑ x : ZMod p, f x := by
  have hbij : Function.Bijective (fun x : ZMod p => c * x + b) := by
    apply Finite.injective_iff_bijective.mp
    intro x y h
    apply mul_left_cancel₀ hc
    exact add_right_cancel h
  exact Fintype.sum_bijective (fun x : ZMod p => c * x + b) hbij
    (fun x => f (c * x + b)) f (fun _ => rfl)

/-- The shifted-square sum equals the unscaled square sum for every nonzero scale. -/
theorem sum_shifted_square {p : ℕ} [Fact p.Prime] (c b : ZMod p) (hc : c ≠ 0) :
    (∑ x : ZMod p, (c * x + b) ^ 2) = ∑ x : ZMod p, x ^ 2 := by
  exact sum_comp_affine (fun x : ZMod p => x ^ 2) hc

end FiniteFieldAffineSum
