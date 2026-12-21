import Mathlib.Data.ZMod.Basic

namespace B25D_2

def eMul3 (x y : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Dual-number multiplication `(u1 + v1*ε)*(u2 + v2*ε) = (u1*u2, u1*v2 + v1*u2)` in `F_3[ε]/(ε^2)`. -/
def dualMul3 (x y : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

/-- Explicit isomorphism `F_3[ε]/(ε^2) → ℤ[ω]/(3)` mapping `u + v*ε ↦ u*(1, 0) + v*(1, 2) = (u + v, 2*v)`. -/
def dualToE3 (x : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 := (x.1 + x.2, 2 * x.2)

/-- Inverse isomorphism `ℤ[ω]/(3) → F_3[ε]/(ε^2)` mapping `(a, b) ↦ (a + b, 2*b)`. -/
def e3ToDual (x : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 := (x.1 + x.2, 2 * x.2)

private lemma iso_mul : ∀ x y : ZMod 3 × ZMod 3,
    dualToE3 (dualMul3 x y) = eMul3 (dualToE3 x) (dualToE3 y) := by decide
private lemma iso_inv1 : ∀ x : ZMod 3 × ZMod 3, e3ToDual (dualToE3 x) = x := by decide
private lemma iso_inv2 : ∀ x : ZMod 3 × ZMod 3, dualToE3 (e3ToDual x) = x := by decide
private lemma unit_iff : ∀ x : ZMod 3 × ZMod 3,
    (∃ y : ZMod 3 × ZMod 3, eMul3 x y = (1, 0)) ↔ x.1 + x.2 ≠ 0 := by decide
private lemma nilp_iff : ∀ x : ZMod 3 × ZMod 3,
    eMul3 x x = (0, 0) ↔ x.1 + x.2 = 0 := by decide

/-- Exact `ℤ[ω]/(3) ≅ F_3[ε]/(ε^2)` Dual-Number Isomorphism & Ramification Theorem:
    1. `ε = (1, 2) = 1 - ω` satisfies `ε^2 = (0, 0)` in `ℤ[ω]/(3)`.
    2. `dualToE3` and `e3ToDual` form an exact multiplicative bijection `F_3[ε]/(ε^2) ≅ ℤ[ω]/(3)`.
    3. Every element `(a, b)` is EITHER a unit (`a + b ≠ 0`, 6 units) OR nilpotent (`a + b = 0`, 3 nilpotents)! -/
theorem eisenstein_mod3_dual_numbers :
    (eMul3 (1, 2) (1, 2) = (0, 0)) ∧
    (∀ x y, dualToE3 (dualMul3 x y) = eMul3 (dualToE3 x) (dualToE3 y)) ∧
    (∀ x, e3ToDual (dualToE3 x) = x ∧ dualToE3 (e3ToDual x) = x) ∧
    (∀ x, (∃ y, eMul3 x y = (1, 0)) ↔ x.1 + x.2 ≠ 0) ∧
    (∀ x, eMul3 x x = (0, 0) ↔ x.1 + x.2 = 0) :=
  ⟨by decide, iso_mul, fun x => ⟨iso_inv1 x, iso_inv2 x⟩, unit_iff, nilp_iff⟩

end B25D_2
