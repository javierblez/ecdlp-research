import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic

/-!
# Abstract ECDLP Foundation (T-0005)

Machine-checked foundations for the general Elliptic Curve Discrete Logarithm Problem:
- integer scalar multiplication as an additive group homomorphism;
- exact prime-order soundness (`r.Prime → P ≠ 0 → r • P = 0 → addOrderOf P = r`);
- uniqueness of the discrete logarithm modulo `r`;
- abstract `IsDiscreteLog` predicate and uniqueness theorem for downstream R1–R3 reductions.
-/

namespace ECDLPFoundation

/-- Integer scalar multiplication on a base point `P` as an additive homomorphism `ℤ →+ G`. -/
def scalarMulHom {G : Type*} [AddGroup G] (P : G) : ℤ →+ G where
  toFun := fun k => k • P
  map_zero' := zero_zsmul P
  map_add' := fun a b => add_zsmul P a b

theorem scalar_mul_add {G : Type*} [AddGroup G] (P : G) (a b : ℤ) :
    (a + b) • P = a • P + b • P :=
  add_zsmul P a b

theorem scalar_mul_sub {G : Type*} [AddGroup G] (P : G) (a b : ℤ) :
    (a - b) • P = a • P - b • P :=
  sub_zsmul P a b

theorem scalar_mul_neg {G : Type*} [AddGroup G] (P : G) (a : ℤ) :
    (-a) • P = -(a • P) :=
  neg_zsmul P a

/-- Prime-order soundness: if `r` is prime, `P ≠ 0`, and `r • P = 0`, then `addOrderOf P = r`. -/
theorem order_eq_of_prime {G : Type*} [AddGroup G] (P : G) (r : ℕ)
    (hr : r.Prime) (hP : P ≠ 0) (h : r • P = 0) : addOrderOf P = r := by
  have hdvd : addOrderOf P ∣ r := addOrderOf_dvd_of_nsmul_eq_zero h
  rcases hr.eq_one_or_self_of_dvd (addOrderOf P) hdvd with h1 | hr_eq
  · exact absurd (addOrderOf_eq_one_iff.mp h1) hP
  · exact hr_eq

/-- Uniqueness of the discrete logarithm modulo the exact order `r = addOrderOf P`. -/
theorem dlog_unique_mod_order {G : Type*} [AddGroup G] (P : G) (r : ℕ)
    (hord : addOrderOf P = r) (k₁ k₂ : ℤ) :
    k₁ • P = k₂ • P ↔ (k₁ : ZMod r) = (k₂ : ZMod r) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · intro h
    have hsub : (k₂ - k₁) • P = 0 := by
      rw [sub_zsmul, h, sub_self]
    have hdvd : (addOrderOf P : ℤ) ∣ k₂ - k₁ := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hsub
    rwa [hord] at hdvd
  · intro hdvd
    rw [← hord] at hdvd
    have hsub : (k₂ - k₁) • P = 0 := addOrderOf_dvd_iff_zsmul_eq_zero.mp hdvd
    rw [sub_zsmul, sub_eq_zero] at hsub
    exact hsub.symm

/-- Abstract ECDLP relation: `n : ZMod r` is the discrete logarithm of `Q` to base `P`. -/
def IsDiscreteLog {G : Type*} [AddGroup G] (P Q : G) (r : ℕ) (n : ZMod r) : Prop :=
  (n.val : ℤ) • P = Q

/-- For a prime-order base point `P`, the discrete logarithm `n : ZMod r` is unique. -/
theorem isDiscreteLog_unique {G : Type*} [AddGroup G] (P Q : G) (r : ℕ)
    (hr : r.Prime) (hP : P ≠ 0) (hrP : r • P = 0)
    (n₁ n₂ : ZMod r) (h₁ : IsDiscreteLog P Q r n₁) (h₂ : IsDiscreteLog P Q r n₂) :
    n₁ = n₂ := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  have hord : addOrderOf P = r := order_eq_of_prime P r hr hP hrP
  have heq : (n₁.val : ℤ) • P = (n₂.val : ℤ) • P := h₁.trans h₂.symm
  have hcast : ((n₁.val : ℤ) : ZMod r) = ((n₂.val : ℤ) : ZMod r) :=
    (dlog_unique_mod_order P r hord n₁.val n₂.val).mp heq
  simpa [ZMod.natCast_zmod_val] using hcast

end ECDLPFoundation
