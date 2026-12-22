import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B41G_2

def dikPhi2 {F : Type*} [Field F] (a x y : F) : F × F :=
  (x + a + 16 * a / x, y * (1 - 16 * a / x ^ 2))

def dikPhi2Dual {F : Type*} [Field F] (a X Y : F) : F × F :=
  ((X - 2 * a + a * (a - 64) / X) / 4, Y * (1 - a * (a - 64) / X ^ 2) / 8)

def dikAffDbl {F : Type*} [Field F] (a x y : F) : F × F :=
  let s := (3 * x ^ 2 + 2 * a * x + 16 * a) / (2 * y)
  let x2 := s ^ 2 - a - 2 * x
  (x2, s * (x - x2) - y)

/-- Doche-Icart-Kohel (PKC 2006) `2`-Isogeny Oriented Curve Model `E_{2,a} : y^2 = x^3 + a*x^2 + 16*a*x`:
    Forward `φ_2`, Dual `φ̂_2`, and Exact Affine Doubling Factorization `φ̂_2 ∘ φ_2 = [2]` Theorem. -/
theorem doche_icart_kohel_2isogeny_model {F : Type*} [Field F] (a : F) (h2 : (2 : F) ≠ 0) :
    (∀ x y : F, y ^ 2 = x ^ 3 + a * x ^ 2 + 16 * a * x → x ≠ 0 →
      let (X, Y) := dikPhi2 a x y
      Y ^ 2 = X ^ 3 - 2 * a * X ^ 2 + a * (a - 64) * X) ∧
    (∀ X Y : F, Y ^ 2 = X ^ 3 - 2 * a * X ^ 2 + a * (a - 64) * X → X ≠ 0 →
      let (x', y') := dikPhi2Dual a X Y
      y' ^ 2 = x' ^ 3 + a * x' ^ 2 + 16 * a * x') ∧
    (∀ x y : F, y ^ 2 = x ^ 3 + a * x ^ 2 + 16 * a * x → x ≠ 0 → y ≠ 0 →
      let (X, Y) := dikPhi2 a x y
      X ≠ 0 → dikPhi2Dual a X Y = dikAffDbl a x y) := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
  have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by ring]; exact pow_ne_zero 3 h2
  refine ⟨?_, ?_, ?_⟩
  · intro x y hon hx
    unfold dikPhi2; dsimp only
    field_simp [hx]; ring_nf; simp only [hon]; ring
  · intro X Y hon hX
    unfold dikPhi2Dual; dsimp only
    field_simp [h2, h4, h8, hX]; ring_nf; simp only [hon]; ring
  · intro x y hon hx hy hX
    have hXeq : x + a + 16 * a / x = y ^ 2 / x ^ 2 := by
      field_simp [hx]; rw [hon]; ring
    have hy4 : y ^ 4 = (x ^ 3 + a * x ^ 2 + 16 * a * x) ^ 2 := by
      rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hon]
    unfold dikPhi2Dual dikAffDbl; dsimp only
    rw [hXeq]
    apply Prod.ext
    · field_simp [h2, h4, hx, hy]; ring_nf; simp only [hon, hy4]; ring
    · field_simp [h2, h4, h8, hx, hy]; ring_nf; simp only [hon, hy4]; ring

end B41G_2
