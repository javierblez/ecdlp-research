import Mathlib.Data.ZMod.Basic

namespace B26D_1

def eMul5 (x y : ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm5 (x : ZMod 5 × ZMod 5) : ZMod 5 :=
  x.1 * x.1 - x.1 * x.2 + x.2 * x.2

def eInv5 (x : ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 :=
  let n := eNorm5 x
  let ninv := n * n * n
  ((x.1 - x.2) * ninv, (-x.2) * ninv)

def ePow5 (x : ZMod 5 × ZMod 5) : ℕ → ZMod 5 × ZMod 5
  | 0 => (1, 0)
  | n + 1 => eMul5 (ePow5 x n) x

private lemma norm5_nz : ∀ x : ZMod 5 × ZMod 5, x ≠ (0, 0) → eNorm5 x ≠ 0 := by decide
private lemma inv5_ok : ∀ x : ZMod 5 × ZMod 5, x ≠ (0, 0) → eMul5 x (eInv5 x) = (1, 0) := by decide
private lemma mul5_comm : ∀ x y : ZMod 5 × ZMod 5, eMul5 x y = eMul5 y x := by decide
private lemma mul5_no_zd : ∀ x y : ZMod 5 × ZMod 5, eMul5 x y = (0, 0) → x = (0, 0) ∨ y = (0, 0) := by decide

/-- Exact Inert-Prime Eisenstein Quotient Field `ℤ[ω]/(5) ≅ F_{25}` Theorem:
    1. Every nonzero residue `x ≠ (0, 0)` has nonzero Eisenstein norm `a^2 - a*b + b^2 ≠ 0` in `F_5`.
    2. Explicit formula `eInv5 x` is a two-sided field inverse and `ℤ[ω]/(5)` is zero-divisor-free.
    3. `g = (1, 3)` is a primitive cyclic generator of order `24` (`g^24 = 1`, `g^12 ≠ 1`, `g^8 ≠ 1`)! -/
theorem eisenstein_mod5_is_field_f25 :
    (∀ x, x ≠ (0, 0) → eNorm5 x ≠ 0) ∧
    (∀ x, x ≠ (0, 0) → eMul5 x (eInv5 x) = (1, 0)) ∧
    (∀ x y, eMul5 x y = eMul5 y x) ∧
    (∀ x y, eMul5 x y = (0, 0) → x = (0, 0) ∨ y = (0, 0)) ∧
    (ePow5 (1, 3) 24 = (1, 0) ∧ ePow5 (1, 3) 12 ≠ (1, 0) ∧ ePow5 (1, 3) 8 ≠ (1, 0)) :=
  ⟨norm5_nz, inv5_ok, mul5_comm, mul5_no_zd, by decide, by decide, by decide⟩

end B26D_1
