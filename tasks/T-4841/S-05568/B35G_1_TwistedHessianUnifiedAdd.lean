import Mathlib.Tactic.Ring

namespace B35G_1

/-- Bernstein-Kohel-Lange (AFRICACRYPT 2015) Twisted Hessian unified rotated addition (`add-2015-bkl`). -/
def thRotAdd {R : Type*} [CommRing R] (a : R) (P Q : R × R × R) : R × R × R :=
  let (X1, Y1, Z1) := P
  let (X2, Y2, Z2) := Q
  (X1 * Z1 * Z2 ^ 2 - Y1 ^ 2 * X2 * Y2,
   Y1 * Z1 * Y2 ^ 2 - a * X1 ^ 2 * X2 * Z2,
   a * X1 * Y1 * X2 ^ 2 - Z1 ^ 2 * Y2 * Z2)

/-- Bernstein-Kohel-Lange (2015) Twisted Hessian standard addition law. -/
def thStdAdd {R : Type*} [CommRing R] (P Q : R × R × R) : R × R × R :=
  let (X1, Y1, Z1) := P
  let (X2, Y2, Z2) := Q
  (X1 ^ 2 * Y2 * Z2 - X2 ^ 2 * Y1 * Z1,
   Z1 ^ 2 * X2 * Y2 - Z2 ^ 2 * X1 * Y1,
   Y1 ^ 2 * X2 * Z2 - Y2 ^ 2 * X1 * Z1)

/-- Bernstein-Kohel-Lange (2015) Twisted Hessian Unified Rotated Addition Homogeneity, Neutrality,
    Projective Standard-Law Agreement & Exact Curve Closure Theorem over ANY `CommRing R`. -/
theorem bkl2015_twisted_hessian_unified_addition {R : Type*} [CommRing R]
    (a d X1 Y1 Z1 X2 Y2 Z2 : R)
    (hon1 : a * X1 ^ 3 + Y1 ^ 3 + Z1 ^ 3 = d * X1 * Y1 * Z1)
    (hon2 : a * X2 ^ 3 + Y2 ^ 3 + Z2 ^ 3 = d * X2 * Y2 * Z2) :
    let (X3, Y3, Z3) := thRotAdd a (X1, Y1, Z1) (X2, Y2, Z2)
    let (sX3, sY3, sZ3) := thStdAdd (X1, Y1, Z1) (X2, Y2, Z2)
    (∀ l1 l2 : R, thRotAdd a (l1 * X1, l1 * Y1, l1 * Z1) (l2 * X2, l2 * Y2, l2 * Z2) =
      ((l1 ^ 2 * l2 ^ 2) * X3, (l1 ^ 2 * l2 ^ 2) * Y3, (l1 ^ 2 * l2 ^ 2) * Z3)) ∧
    (thRotAdd a (X1, Y1, Z1) (0, -1, 1) = (Z1 * X1, Z1 * Y1, Z1 * Z1)) ∧
    (X3 * sY3 = Y3 * sX3 ∧ X3 * sZ3 = Z3 * sX3) ∧
    (a * X3 ^ 3 + Y3 ^ 3 + Z3 ^ 3 = d * X3 * Y3 * Z3) := by
  dsimp only
  have h13 : Z1 ^ 3 = d * X1 * Y1 * Z1 - a * X1 ^ 3 - Y1 ^ 3 := by
    calc Z1 ^ 3 = (a * X1 ^ 3 + Y1 ^ 3 + Z1 ^ 3) - a * X1 ^ 3 - Y1 ^ 3 := by ring
      _ = d * X1 * Y1 * Z1 - a * X1 ^ 3 - Y1 ^ 3 := by rw [hon1]
  have h23 : Z2 ^ 3 = d * X2 * Y2 * Z2 - a * X2 ^ 3 - Y2 ^ 3 := by
    calc Z2 ^ 3 = (a * X2 ^ 3 + Y2 ^ 3 + Z2 ^ 3) - a * X2 ^ 3 - Y2 ^ 3 := by ring
      _ = d * X2 * Y2 * Z2 - a * X2 ^ 3 - Y2 ^ 3 := by rw [hon2]
  have h14 : Z1 ^ 4 = Z1 * (d * X1 * Y1 * Z1 - a * X1 ^ 3 - Y1 ^ 3) := by
    calc Z1 ^ 4 = Z1 * Z1 ^ 3 := by ring
      _ = Z1 * (d * X1 * Y1 * Z1 - a * X1 ^ 3 - Y1 ^ 3) := by rw [h13]
  have h24 : Z2 ^ 4 = Z2 * (d * X2 * Y2 * Z2 - a * X2 ^ 3 - Y2 ^ 3) := by
    calc Z2 ^ 4 = Z2 * Z2 ^ 3 := by ring
      _ = Z2 * (d * X2 * Y2 * Z2 - a * X2 ^ 3 - Y2 ^ 3) := by rw [h23]
  have h15 : Z1 ^ 5 = Z1 ^ 2 * (d * X1 * Y1 * Z1 - a * X1 ^ 3 - Y1 ^ 3) := by
    calc Z1 ^ 5 = Z1 ^ 2 * Z1 ^ 3 := by ring
      _ = Z1 ^ 2 * (d * X1 * Y1 * Z1 - a * X1 ^ 3 - Y1 ^ 3) := by rw [h13]
  have h25 : Z2 ^ 5 = Z2 ^ 2 * (d * X2 * Y2 * Z2 - a * X2 ^ 3 - Y2 ^ 3) := by
    calc Z2 ^ 5 = Z2 ^ 2 * Z2 ^ 3 := by ring
      _ = Z2 ^ 2 * (d * X2 * Y2 * Z2 - a * X2 ^ 3 - Y2 ^ 3) := by rw [h23]
  have h16 : Z1 ^ 6 = (d * X1 * Y1 * Z1 - a * X1 ^ 3 - Y1 ^ 3) ^ 2 := by
    calc Z1 ^ 6 = (Z1 ^ 3) ^ 2 := by ring
      _ = (d * X1 * Y1 * Z1 - a * X1 ^ 3 - Y1 ^ 3) ^ 2 := by rw [h13]
  have h26 : Z2 ^ 6 = (d * X2 * Y2 * Z2 - a * X2 ^ 3 - Y2 ^ 3) ^ 2 := by
    calc Z2 ^ 6 = (Z2 ^ 3) ^ 2 := by ring
      _ = (d * X2 * Y2 * Z2 - a * X2 ^ 3 - Y2 ^ 3) ^ 2 := by rw [h23]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro l1 l2
    unfold thRotAdd; dsimp only
    apply Prod.ext <;> [ring; (apply Prod.ext <;> ring)]
  · unfold thRotAdd; dsimp only
    apply Prod.ext <;> [ring; (apply Prod.ext <;> ring)]
  · unfold thRotAdd thStdAdd; dsimp only
    rw [← sub_eq_zero]
    ring_nf
    simp only [h13, h24]
    ring
  · unfold thRotAdd thStdAdd; dsimp only
    rw [← sub_eq_zero]
    ring_nf
    simp only [h13, h23]
    ring
  · unfold thRotAdd; dsimp only
    rw [← sub_eq_zero]
    ring_nf
    simp only [h16, h26, h15, h25, h14, h24, h13, h23]
    ring_nf

end B35G_1
