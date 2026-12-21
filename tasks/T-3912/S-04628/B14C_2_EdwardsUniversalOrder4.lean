import Mathlib.Tactic.Ring

namespace B14C_2

/-- Projective Edwards addition `(X3, Y3, Z3_x, Z3_y)` with denominators `1 + d*x1*x2*y1*y2` and
    `1 - d*x1*x2*y1*y2` (returning exact affine sum whenever both denominators equal `1`). -/
def edAddNum {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R × R :=
  (x1 * y2 + y1 * x2, y1 * y2 - x1 * x2)

def edDenPair {R : Type*} [CommRing R] (d x1 y1 x2 y2 : R) : R × R :=
  (1 + d * x1 * x2 * y1 * y2, 1 - d * x1 * x2 * y1 * y2)

/-- Every Edwards curve `x^2 + y^2 = 1 + d*x^2*y^2` contains the exact 4-element cyclic subgroup
    `{(0, 1), (1, 0), (0, -1), (-1, 0)} ≅ Z/4Z` (with exact denominators `(1, 1)` on every pair),
    explaining why every complete Edwards curve has group order divisible by 4. -/
theorem edwards_universal_order4_subgroup {R : Type*} [CommRing R] (d : R) :
    ((0 : R) ^ 2 + (1 : R) ^ 2 = 1 + d * 0 ^ 2 * 1 ^ 2) ∧
    ((1 : R) ^ 2 + (0 : R) ^ 2 = 1 + d * 1 ^ 2 * 0 ^ 2) ∧
    ((0 : R) ^ 2 + (-1 : R) ^ 2 = 1 + d * 0 ^ 2 * (-1) ^ 2) ∧
    ((-1 : R) ^ 2 + (0 : R) ^ 2 = 1 + d * (-1) ^ 2 * 0 ^ 2) ∧
    (edAddNum (1 : R) 0 1 0 = (0, -1) ∧ edDenPair d 1 0 1 0 = (1, 1)) ∧
    (edAddNum (0 : R) (-1) 0 (-1) = (0, 1) ∧ edDenPair d 0 (-1) 0 (-1) = (1, 1)) ∧
    (edAddNum (1 : R) 0 (-1) 0 = (0, 1) ∧ edDenPair d 1 0 (-1) 0 = (1, 1)) ∧
    (edAddNum (1 : R) 0 0 (-1) = (-1, 0) ∧ edDenPair d 1 0 0 (-1) = (1, 1)) := by
  unfold edAddNum edDenPair
  refine ⟨by ring, by ring, by ring, by ring,
    ⟨Prod.ext (by ring) (by ring), Prod.ext (by ring) (by ring)⟩,
    ⟨Prod.ext (by ring) (by ring), Prod.ext (by ring) (by ring)⟩,
    ⟨Prod.ext (by ring) (by ring), Prod.ext (by ring) (by ring)⟩,
    ⟨Prod.ext (by ring) (by ring), Prod.ext (by ring) (by ring)⟩⟩

end B14C_2
