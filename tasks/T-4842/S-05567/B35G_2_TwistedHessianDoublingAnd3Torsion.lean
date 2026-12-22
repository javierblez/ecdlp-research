import Mathlib.Tactic.Ring

namespace B35G_2

def thRotAdd {R : Type*} [CommRing R] (a : R) (P Q : R × R × R) : R × R × R :=
  let (X1, Y1, Z1) := P
  let (X2, Y2, Z2) := Q
  (X1 * Z1 * Z2 ^ 2 - Y1 ^ 2 * X2 * Y2,
   Y1 * Z1 * Y2 ^ 2 - a * X1 ^ 2 * X2 * Z2,
   a * X1 * Y1 * X2 ^ 2 - Z1 ^ 2 * Y2 * Z2)

/-- Bernstein-Kohel-Lange (2015) Twisted Hessian projective doubling (`dbl-2015-bkl`). -/
def thDbl {R : Type*} [CommRing R] (a : R) (P : R × R × R) : R × R × R :=
  let (X, Y, Z) := P
  (X * (Y ^ 3 - Z ^ 3), Z * (a * X ^ 3 - Y ^ 3), Y * (Z ^ 3 - a * X ^ 3))

/-- Bernstein-Kohel-Lange (2015) Twisted Hessian Projective Doubling, Rotated-Addition Unification,
    Exact Curve Closure & Canonical Order-3 Torsion Subgroup Theorem over ANY `CommRing R`. -/
theorem bkl2015_twisted_hessian_doubling_and_3torsion {R : Type*} [CommRing R]
    (a d X Y Z ω : R)
    (hon : a * X ^ 3 + Y ^ 3 + Z ^ 3 = d * X * Y * Z)
    (hω : ω ^ 2 + ω + 1 = 0) :
    let (X3, Y3, Z3) := thDbl a (X, Y, Z)
    (thRotAdd a (X, Y, Z) (X, Y, Z) = (-X3, -Y3, -Z3)) ∧
    (∀ l : R, thDbl a (l * X, l * Y, l * Z) = (l ^ 4 * X3, l ^ 4 * Y3, l ^ 4 * Z3)) ∧
    (a * X3 ^ 3 + Y3 ^ 3 + Z3 ^ 3 = d * X3 * Y3 * Z3) ∧
    (a * 0 ^ 3 + (-ω) ^ 3 + 1 ^ 3 = d * 0 * (-ω) * 1 ∧
     thDbl a (0, -ω, 1) = (0, 1, -ω) ∧
     thRotAdd a (0, -ω, 1) (0, -ω ^ 2, 1) = (0, -ω ^ 2, ω ^ 2)) := by
  dsimp only
  have hω3 : ω ^ 3 = 1 := by
    calc ω ^ 3 = (ω - 1) * (ω ^ 2 + ω + 1) + 1 := by ring
      _ = (ω - 1) * 0 + 1 := by rw [hω]
      _ = 1 := by ring
  have hZ3 : Z ^ 3 = d * X * Y * Z - a * X ^ 3 - Y ^ 3 := by
    calc Z ^ 3 = (a * X ^ 3 + Y ^ 3 + Z ^ 3) - a * X ^ 3 - Y ^ 3 := by ring
      _ = d * X * Y * Z - a * X ^ 3 - Y ^ 3 := by rw [hon]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold thRotAdd thDbl; dsimp only
    apply Prod.ext <;> [ring; (apply Prod.ext <;> ring)]
  · intro l
    unfold thDbl; dsimp only
    apply Prod.ext <;> [ring; (apply Prod.ext <;> ring)]
  · unfold thDbl; dsimp only
    rw [← sub_eq_zero, hZ3]; ring_nf; rw [hZ3]; ring
  · calc a * 0 ^ 3 + (-ω) ^ 3 + 1 ^ 3 = 1 - ω ^ 3 := by ring
      _ = 1 - 1 := by rw [hω3]
      _ = d * 0 * (-ω) * 1 := by ring
  · unfold thDbl; dsimp only
    apply Prod.ext
    · ring
    · apply Prod.ext
      · calc 1 * (a * 0 ^ 3 - (-ω) ^ 3) = ω ^ 3 := by ring
          _ = 1 := hω3
      · ring
  · unfold thRotAdd; dsimp only
    apply Prod.ext
    · ring
    · apply Prod.ext
      · calc (-ω) * 1 * (-ω ^ 2) ^ 2 - a * 0 ^ 2 * 0 * 1 = -ω ^ 2 * ω ^ 3 := by ring
          _ = -ω ^ 2 * 1 := by rw [hω3]
          _ = -ω ^ 2 := by ring
      · ring

end B35G_2
