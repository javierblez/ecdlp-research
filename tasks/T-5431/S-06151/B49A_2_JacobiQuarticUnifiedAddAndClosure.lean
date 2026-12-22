import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B49A_2

def jqAdd {F : Type*} [Field F] (a x1 y1 x2 y2 : F) : F × F :=
  let d := 1 - x1 ^ 2 * x2 ^ 2
  ((x1 * y2 + y1 * x2) / d,
   ((1 + x1 ^ 2 * x2 ^ 2) * (y1 * y2 + 2 * a * x1 * x2) + 2 * x1 * x2 * (x1 ^ 2 + x2 ^ 2)) / d ^ 2)

private theorem jq_closure_poly {R : Type*} [CommRing R] (a x1 y1 x2 y2 : R)
    (h1 : y1 ^ 2 = x1 ^ 4 + 2 * a * x1 ^ 2 + 1)
    (h2 : y2 ^ 2 = x2 ^ 4 + 2 * a * x2 ^ 2 + 1) :
    let D := 1 - x1 ^ 2 * x2 ^ 2
    let X := x1 * y2 + y1 * x2
    let Y := (1 + x1 ^ 2 * x2 ^ 2) * (y1 * y2 + 2 * a * x1 * x2) + 2 * x1 * x2 * (x1 ^ 2 + x2 ^ 2)
    Y ^ 2 = X ^ 4 + 2 * a * X ^ 2 * D ^ 2 + D ^ 4 := by
  have hy1_3 : y1 ^ 3 = y1 * (x1 ^ 4 + 2 * a * x1 ^ 2 + 1) := by
    rw [show y1 ^ 3 = y1 * y1 ^ 2 by ring, h1]
  have hy2_3 : y2 ^ 3 = y2 * (x2 ^ 4 + 2 * a * x2 ^ 2 + 1) := by
    rw [show y2 ^ 3 = y2 * y2 ^ 2 by ring, h2]
  have hy1_4 : y1 ^ 4 = (x1 ^ 4 + 2 * a * x1 ^ 2 + 1) ^ 2 := by
    rw [show y1 ^ 4 = (y1 ^ 2) ^ 2 by ring, h1]
  have hy2_4 : y2 ^ 4 = (x2 ^ 4 + 2 * a * x2 ^ 2 + 1) ^ 2 := by
    rw [show y2 ^ 4 = (y2 ^ 2) ^ 2 by ring, h2]
  dsimp only
  ring_nf
  simp only [hy1_4, hy2_4, hy1_3, hy2_3, h1, h2]
  ring

/-- Billet-Joye (2003) Jacobi Quartic `y^2 = x^4 + 2*a*x^2 + 1` Unified Addition Law over ANY `Field F`:
    Identity `(0, 1)`, Negation `(-x, y)`, Commutativity & Exact Curve Closure. -/
theorem jacobi_quartic_unified_add_and_closure {F : Type*} [Field F] (a : F) :
    (∀ x y : F, jqAdd a x y 0 1 = (x, y) ∧ jqAdd a 0 1 x y = (x, y)) ∧
    (∀ x y : F, y ^ 2 = x ^ 4 + 2 * a * x ^ 2 + 1 → 1 - x ^ 4 ≠ 0 → jqAdd a x y (-x) y = (0, 1)) ∧
    (∀ x1 y1 x2 y2 : F, jqAdd a x1 y1 x2 y2 = jqAdd a x2 y2 x1 y1) ∧
    (∀ x1 y1 x2 y2 : F,
      y1 ^ 2 = x1 ^ 4 + 2 * a * x1 ^ 2 + 1 → y2 ^ 2 = x2 ^ 4 + 2 * a * x2 ^ 2 + 1 →
      1 - x1 ^ 2 * x2 ^ 2 ≠ 0 →
      let (x3, y3) := jqAdd a x1 y1 x2 y2
      y3 ^ 2 = x3 ^ 4 + 2 * a * x3 ^ 2 + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    constructor <;> (unfold jqAdd; apply Prod.ext <;> simp)
  · intro x y hon hd
    unfold jqAdd
    have hd' : 1 - x ^ 2 * (-x) ^ 2 = 1 - x ^ 4 := by ring
    apply Prod.ext
    · dsimp only; rw [show x * y + y * -x = 0 by ring, zero_div]
    · dsimp only; rw [hd']
      rw [div_eq_iff (pow_ne_zero 2 hd)]
      calc (1 + x ^ 2 * (-x) ^ 2) * (y * y + 2 * a * x * -x) + 2 * x * -x * (x ^ 2 + (-x) ^ 2)
          = (1 + x ^ 4) * (y ^ 2 - 2 * a * x ^ 2) - 4 * x ^ 4 := by ring
        _ = (1 + x ^ 4) * ((x ^ 4 + 2 * a * x ^ 2 + 1) - 2 * a * x ^ 2) - 4 * x ^ 4 := by rw [hon]
        _ = 1 * (1 - x ^ 4) ^ 2 := by ring
  · intro x1 y1 x2 y2
    unfold jqAdd; apply Prod.ext
    · dsimp only; congr 1 <;> ring
    · dsimp only; congr 1 <;> ring
  · intro x1 y1 x2 y2 h1 h2 hd
    unfold jqAdd; dsimp only
    have hpoly := jq_closure_poly a x1 y1 x2 y2 h1 h2
    dsimp only at hpoly
    field_simp [hd]
    rw [show ((1 + x1 ^ 2 * x2 ^ 2) * (y1 * y2 + x1 * x2 * 2 * a) + x1 * x2 * 2 * (x1 ^ 2 + x2 ^ 2)) ^ 2 =
        ((1 + x1 ^ 2 * x2 ^ 2) * (y1 * y2 + 2 * a * x1 * x2) + 2 * x1 * x2 * (x1 ^ 2 + x2 ^ 2)) ^ 2 by ring, hpoly]
    ring

end B49A_2
