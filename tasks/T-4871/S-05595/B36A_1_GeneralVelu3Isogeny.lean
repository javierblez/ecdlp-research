import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B36A_1

/-- Vélu's (1971) general `(a, b)` short-Weierstrass 3-isogeny from rational 3-torsion `(x0, y0)`. -/
def velu3 {F : Type*} [Field F] (a x0 y0 : F) (P : F × F) : F × F :=
  let (x, y) := P
  let t := 2 * (3 * x0 ^ 2 + a)
  let u := 4 * y0 ^ 2
  let d := x - x0
  (x + t / d + u / d ^ 2, y * (1 - t / d ^ 2 - 2 * u / d ^ 3))

/-- Vélu (1971) General `(a, b)` Short-Weierstrass 3-Isogeny Negation Equivariance & Exact Codomain
    Curve Preservation Theorem over ANY `Field F`. -/
theorem velu_general_3isogeny_preservation {F : Type*} [Field F]
    (a b x0 y0 x y : F)
    (hon0 : y0 ^ 2 = x0 ^ 3 + a * x0 + b)
    (hpsi3 : 3 * x0 ^ 4 + 6 * a * x0 ^ 2 + 12 * b * x0 - a ^ 2 = 0)
    (hon : y ^ 2 = x ^ 3 + a * x + b)
    (hne : x ≠ x0) :
    let t := 2 * (3 * x0 ^ 2 + a)
    let u := 4 * y0 ^ 2
    let w := u + x0 * t
    let A' := a - 5 * t
    let B' := b - 7 * w
    let (X, Y) := velu3 a x0 y0 (x, y)
    (velu3 a x0 y0 (x, -y) = (X, -Y)) ∧
    (Y ^ 2 = X ^ 3 + A' * X + B') := by
  dsimp only
  refine ⟨?_, ?_⟩
  · unfold velu3; dsimp only; apply Prod.ext <;> ring
  · unfold velu3; dsimp only
    set d := x - x0
    have hd : d ≠ 0 := sub_ne_zero.mpr hne
    have hx : x = d + x0 := by dsimp only [d]; ring
    rw [← sub_eq_zero]
    field_simp [hd]
    rw [hon, hon0, hx, mul_zero]
    calc _ = (3 * x0 ^ 4 + 6 * a * x0 ^ 2 + 12 * b * x0 - a ^ 2) *
               (12 * (x0 ^ 3 + a * x0 + b) * d ^ 2 + 4 * (3 * x0 ^ 2 + a) * d ^ 3 - 6 * d ^ 5) := by ring
      _ = 0 := by rw [hpsi3]; ring

end B36A_1
