import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace B41G_1

def onHuff {F : Type*} [Field F] (a b x y : F) : Prop :=
  a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1)

def huffAdd {F : Type*} [Field F] (x1 y1 x2 y2 : F) : F × F :=
  ((x1 + x2) * (1 + y1 * y2) / ((1 + x1 * x2) * (1 - y1 * y2)),
   (y1 + y2) * (1 + x1 * x2) / ((1 - x1 * x2) * (1 + y1 * y2)))

def huffCof {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  1 - x2 ^ 2 - y2 ^ 2 - 3 * x2 ^ 2 * y2 ^ 2
  - y1 * y2 + y1 * y2 ^ 3 - 3 * y1 * x2 ^ 2 * y2 - y1 * x2 ^ 2 * y2 ^ 3
  - x1 * x2 - 3 * x1 * x2 * y2 ^ 2 + x1 * x2 ^ 3 - x1 * x2 ^ 3 * y2 ^ 2
  - 3 * x1 * y1 * x2 * y2 - x1 * y1 * x2 * y2 ^ 3 - x1 * y1 * x2 ^ 3 * y2 + x1 * y1 * x2 ^ 3 * y2 ^ 3

/-- Joye-Tibouchi-Vergnaud (CT-RSA 2010) Huff Curves (`a*x*(y^2 - 1) = b*y*(x^2 - 1)`)
    Parameter-Free Unified Addition, Commutativity, Identity, Inverse & Unified Doubling Theorem. -/
theorem huff_curves_unified_addition_law {F : Type*} [Field F] (a b : F) :
    (∀ x1 y1 x2 y2 : F, onHuff a b x1 y1 → onHuff a b x2 y2 →
      1 + x1 * x2 ≠ 0 → 1 - x1 * x2 ≠ 0 → 1 + y1 * y2 ≠ 0 → 1 - y1 * y2 ≠ 0 →
      let (x3, y3) := huffAdd x1 y1 x2 y2
      onHuff a b x3 y3) ∧
    (∀ x1 y1 x2 y2 : F, huffAdd x1 y1 x2 y2 = huffAdd x2 y2 x1 y1) ∧
    (∀ x y : F, onHuff a b 0 0 ∧ huffAdd x y 0 0 = (x, y) ∧ huffAdd 0 0 x y = (x, y)) ∧
    (∀ x y : F, onHuff a b x y →
      onHuff a b (-x) (-y) ∧ (1 - x ^ 2 ≠ 0 → 1 + x ^ 2 ≠ 0 → 1 - y ^ 2 ≠ 0 → 1 + y ^ 2 ≠ 0 →
        huffAdd x y (-x) (-y) = (0, 0))) ∧
    (∀ x y : F, onHuff a b x y → 1 + x ^ 2 ≠ 0 → 1 - x ^ 2 ≠ 0 → 1 + y ^ 2 ≠ 0 → 1 - y ^ 2 ≠ 0 →
      let (xd, yd) := huffAdd x y x y
      onHuff a b xd yd) := by
  have hcl : ∀ x1 y1 x2 y2 : F, onHuff a b x1 y1 → onHuff a b x2 y2 →
      1 + x1 * x2 ≠ 0 → 1 - x1 * x2 ≠ 0 → 1 + y1 * y2 ≠ 0 → 1 - y1 * y2 ≠ 0 →
      onHuff a b (huffAdd x1 y1 x2 y2).1 (huffAdd x1 y1 x2 y2).2 := by
    intro x1 y1 x2 y2 h1 h2 hx1 hx2 hy1 hy2
    unfold onHuff huffAdd at *; dsimp only
    have he1 : a * x1 * (y1 ^ 2 - 1) - b * y1 * (x1 ^ 2 - 1) = 0 := sub_eq_zero.mpr h1
    have he2 : a * x2 * (y2 ^ 2 - 1) - b * y2 * (x2 ^ 2 - 1) = 0 := sub_eq_zero.mpr h2
    set Nx := (x1 + x2) * (1 + y1 * y2)
    set Dx := (1 + x1 * x2) * (1 - y1 * y2)
    set Ny := (y1 + y2) * (1 + x1 * x2)
    set Dy := (1 - x1 * x2) * (1 + y1 * y2)
    have hDx : Dx ≠ 0 := mul_ne_zero hx1 hy2
    have hDy : Dy ≠ 0 := mul_ne_zero hx2 hy1
    have hsyz :
        a * Nx * (Ny ^ 2 - Dy ^ 2) * Dx - b * Ny * (Nx ^ 2 - Dx ^ 2) * Dy =
        (1 + x1 * x2) * (1 + y1 * y2) *
          (huffCof x1 y1 x2 y2 * (a * x1 * (y1 ^ 2 - 1) - b * y1 * (x1 ^ 2 - 1)) +
           huffCof x2 y2 x1 y1 * (a * x2 * (y2 ^ 2 - 1) - b * y2 * (x2 ^ 2 - 1))) := by
      dsimp only [Nx, Dx, Ny, Dy]; unfold huffCof; ring
    have hgoal : a * Nx * (Ny ^ 2 - Dy ^ 2) * Dx = b * Ny * (Nx ^ 2 - Dx ^ 2) * Dy := by
      apply sub_eq_zero.mp; rw [hsyz, he1, he2]; ring
    field_simp [hDx, hDy]
    linear_combination hgoal
  refine ⟨hcl, ?_, ?_, ?_, ?_⟩
  · intro x1 y1 x2 y2; unfold huffAdd; apply Prod.ext <;> ring
  · intro x y
    refine ⟨by unfold onHuff; ring, ?_, ?_⟩
    · unfold huffAdd; apply Prod.ext <;> simp
    · unfold huffAdd; apply Prod.ext <;> simp
  · intro x y hon
    refine ⟨?_, ?_⟩
    · unfold onHuff at *; linear_combination -hon
    · intro _ _ _ _
      unfold huffAdd; apply Prod.ext <;> simp
  · intro x y hon hx1 hx2 hy1 hy2
    exact hcl x y x y hon hon (by simpa [sq] using hx1) (by simpa [sq] using hx2)
      (by simpa [sq] using hy1) (by simpa [sq] using hy2)

end B41G_1
