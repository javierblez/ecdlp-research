import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B22H_1

/-- Eisenstein Split-Prime Explicit `√(-3)` & CM Cube-Root Correspondence Theorem in `ZMod p`:
    for ANY prime `p` (`2 ≠ 0` in `ZMod p`) splitting as `p = a^2 - a*b + b^2` with `b ≠ 0 mod p`:
    1. `(2*a - b)^2 + 3*b^2 = 4*p` over `ℤ`.
    2. `s = (2*a - b) / b` satisfies `s^2 = -3` in `ZMod p` (explicit square root of `-3`!).
    3. `β = (-1 + s) / 2` equals `(a - b) / b` AND satisfies `β^2 + β + 1 = 0` and `β^3 = 1`! -/
theorem eisenstein_split_prime_sqrt_neg3 (p : ℕ) [Fact p.Prime] (a b : ℤ)
    (hp : (p : ℤ) = a ^ 2 - a * b + b ^ 2)
    (h2 : (2 : ZMod p) ≠ 0) (hb : (b : ZMod p) ≠ 0) :
    let A : ZMod p := (a : ZMod p)
    let B : ZMod p := (b : ZMod p)
    let s : ZMod p := (2 * A - B) / B
    let β : ZMod p := (-1 + s) / 2
    ((2 * a - b) ^ 2 + 3 * b ^ 2 = 4 * (p : ℤ)) ∧
    (s ^ 2 = -3) ∧
    (β = (A - B) / B) ∧
    (β ^ 2 + β + 1 = 0 ∧ β ^ 3 = 1) := by
  dsimp only
  have hint : (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 * (p : ℤ) := by rw [hp]; ring
  have hmod : (2 * (a : ZMod p) - (b : ZMod p)) ^ 2 + 3 * (b : ZMod p) ^ 2 = 0 := by
    have hcast : (((2 * a - b) ^ 2 + 3 * b ^ 2 : ℤ) : ZMod p) = ((4 * (p : ℤ) : ℤ) : ZMod p) :=
      congrArg (Int.cast : ℤ → ZMod p) hint
    push_cast at hcast
    rw [ZMod.natCast_self, mul_zero] at hcast
    exact hcast
  have hmod' : (2 * (a : ZMod p) - (b : ZMod p)) ^ 2 = -(3 * (b : ZMod p) ^ 2) :=
    eq_neg_of_add_eq_zero_left hmod
  have hs2 : ((2 * (a : ZMod p) - (b : ZMod p)) / (b : ZMod p)) ^ 2 = -3 := by
    field_simp
    rw [hmod']; ring
  have hβeq : (-1 + (2 * (a : ZMod p) - (b : ZMod p)) / (b : ZMod p)) / 2 =
      ((a : ZMod p) - (b : ZMod p)) / (b : ZMod p) := by
    field_simp; ring
  have hβpoly : ((-1 + (2 * (a : ZMod p) - (b : ZMod p)) / (b : ZMod p)) / 2) ^ 2 +
      (-1 + (2 * (a : ZMod p) - (b : ZMod p)) / (b : ZMod p)) / 2 + 1 = 0 := by
    set s := (2 * (a : ZMod p) - (b : ZMod p)) / (b : ZMod p)
    have h4 : (4 : ZMod p) ≠ 0 := by rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
    calc ((-1 + s) / 2) ^ 2 + (-1 + s) / 2 + 1
        = (s ^ 2 + 3) / 4 := by field_simp; ring
      _ = (-3 + 3) / 4 := by rw [hs2]
      _ = 0 := by ring
  have hβ3 : ((-1 + (2 * (a : ZMod p) - (b : ZMod p)) / (b : ZMod p)) / 2) ^ 3 = 1 := by
    set β := (-1 + (2 * (a : ZMod p) - (b : ZMod p)) / (b : ZMod p)) / 2
    calc β ^ 3 = (β - 1) * (β ^ 2 + β + 1) + 1 := by ring
      _ = (β - 1) * 0 + 1 := by rw [hβpoly]
      _ = 1 := by ring
  exact ⟨hint, hs2, hβeq, hβpoly, hβ3⟩

end B22H_1
