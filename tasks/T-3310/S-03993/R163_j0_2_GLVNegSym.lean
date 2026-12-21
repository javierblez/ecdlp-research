import Mathlib.Algebra.Group.Basic

/-!
# R163_j0.2: GLV Signed-Component Free Point Negation Identity
In any `AddCommGroup G`, `(-c) • P = c • (-P)`.
-/

theorem glv_signed_neg_sym {G : Type*} [AddCommGroup G] (P : G) (c : ℤ) :
    (-c) • P = c • (-P) := by
  rw [neg_zsmul, zsmul_neg]
