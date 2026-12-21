import Mathlib.Tactic.Ring

namespace B13F_2

/-- Parameter-free projective doubling on the Fermat `j = 0` cubic `X^3 + Y^3 = b*Z^3`. -/
def fermatDbl {R : Type*} [CommRing R] (X Y Z : R) : R × R × R :=
  (X * (X ^ 3 + 2 * Y ^ 3), -Y * (2 * X ^ 3 + Y ^ 3), Z * (X ^ 3 - Y ^ 3))

/-- Exact curve closure of Fermat `j = 0` projective doubling over ANY `CommRing R`:
    `X'^3 + Y'^3 = (X^3 + Y^3) * (X^3 - Y^3)^3 = b * Z'^3`. -/
theorem fermatDbl_curve_closure {R : Type*} [CommRing R] (b X Y Z : R)
    (h : X ^ 3 + Y ^ 3 = b * Z ^ 3) :
    let res := fermatDbl X Y Z
    res.1 ^ 3 + res.2.1 ^ 3 = b * res.2.2 ^ 3 := by
  unfold fermatDbl
  dsimp only
  calc (X * (X ^ 3 + 2 * Y ^ 3)) ^ 3 + (-Y * (2 * X ^ 3 + Y ^ 3)) ^ 3
      = (X ^ 3 + Y ^ 3) * (X ^ 3 - Y ^ 3) ^ 3 := by ring
    _ = (b * Z ^ 3) * (X ^ 3 - Y ^ 3) ^ 3 := by rw [h]
    _ = b * (Z * (X ^ 3 - Y ^ 3)) ^ 3 := by ring

/-- Exact `G_3` CM automorphism `(X, Y, Z) ↦ (w*X, Y, Z)` (`w^3 = 1`) curve preservation and
    doubling equivariance `fermatDbl (w*X, Y, Z) = (w*X', Y', Z')`. -/
theorem fermatDbl_cm_equiv {R : Type*} [CommRing R] (b w X Y Z : R)
    (hw : w ^ 3 = 1) (h : X ^ 3 + Y ^ 3 = b * Z ^ 3) :
    (w * X) ^ 3 + Y ^ 3 = b * Z ^ 3 ∧
    fermatDbl (w * X) Y Z =
      (w * (fermatDbl X Y Z).1, (fermatDbl X Y Z).2.1, (fermatDbl X Y Z).2.2) := by
  unfold fermatDbl
  have hwX : (w * X) ^ 3 = X ^ 3 := by
    calc (w * X) ^ 3 = w ^ 3 * X ^ 3 := by ring
      _ = 1 * X ^ 3 := by rw [hw]
      _ = X ^ 3 := by ring
  refine ⟨?_, ?_⟩
  · rw [hwX]; exact h
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [hwX]; ring
    · rw [hwX]
    · rw [hwX]

end B13F_2
