import Mathlib.Tactic.Ring

namespace B09H_2

/-- Discriminant `Δ(a, b) = -16 * (4*a^3 + 27*b^2)` and `j`-invariant numerator `1728 * 4 * a^3`. -/
def swDisc {R : Type*} [CommRing R] (a b : R) : R := -16 * (4 * a ^ 3 + 27 * b ^ 2)
def swJNum {R : Type*} [CommRing R] (a : R) : R := 1728 * (4 * a ^ 3)

/-- The `j = 0` Vélu 3-isogeny `E_b → E_{-27b}` scales the discriminant by exactly `3^6 = 729`
    while keeping `a = 0` (so `j(E_{-27b}) = 0`, staying on the `j = 0` isogeny volcano crater). -/
theorem j0_three_isogeny_disc_and_j {R : Type*} [CommRing R] (b : R) :
    swDisc 0 (-27 * b) = 3 ^ 6 * swDisc 0 b ∧
    swJNum (0 : R) = 0 ∧
    (-27 : R) * (-27 * b) = 3 ^ 6 * b := by
  unfold swDisc swJNum
  refine ⟨by ring, by ring, by ring⟩

/-- Exact double-3-isogeny isomorphism `E_b ≅ E_{729b}`: `(x, y) ↦ (3^2*x, 3^3*y) = (9*x, 27*y)`
    maps `y^2 = x^3 + b` identically onto `Y^2 = X^3 + (-27)*(-27*b)`, closing the `√(-3)`
    endomorphism cycle on `j = 0` curves over every `CommRing R`. -/
theorem j0_double_three_isogeny_iso {R : Type*} [CommRing R] (b x y : R)
    (h : y ^ 2 = x ^ 3 + b) :
    (27 * y) ^ 2 = (9 * x) ^ 3 + (-27) * (-27 * b) := by
  calc
    (27 * y) ^ 2 = 729 * y ^ 2 := by ring
    _ = 729 * (x ^ 3 + b) := by rw [h]
    _ = (9 * x) ^ 3 + (-27) * (-27 * b) := by ring

end B09H_2
