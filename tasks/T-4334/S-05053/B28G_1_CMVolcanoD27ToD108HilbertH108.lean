import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B28G_1

def hilbertH108 {R : Type*} [CommRing R] (X : R) : R :=
  X ^ 3 - 151013228706000 * X ^ 2 + 224179462188000000 * X - 1879994705688000000000

/-- Classical CM Volcano 2-Isogeny Descent `D = -27 (j = -12288000) → D = -108 (f = 6, h = 3)` &
    Degree-3 Hilbert Class Polynomial `H_{-108}(X)` Theorem over ANY `CommRing R` with `r^3 = 2`. -/
theorem cm_volcano_d27_to_d108_hilbert_h108 {R : Type*} [CommRing R] (r c : R)
    (hr : r ^ 3 = 2) :
    let X0 := c * (5 * r + 4 * r ^ 2)
    let t := c ^ 2 * (120 + 96 * r + 75 * r ^ 2)
    let A2 := c ^ 2 * (-720 - 480 * r - 375 * r ^ 2)
    let B2 := c ^ 3 * (-11132 - 8400 * r - 6720 * r ^ 2)
    let j108 := 50337742902000 + 39953093016000 * r + 31710790944000 * r ^ 2
    (X0 ^ 3 - 120 * c ^ 2 * X0 - 506 * c ^ 3 = 0) ∧
    (3 * X0 ^ 2 - 120 * c ^ 2 = t ∧ -120 * c ^ 2 - 5 * t = A2 ∧ -506 * c ^ 3 - 7 * X0 * t = B2) ∧
    (1728 * 4 * A2 ^ 3 = j108 * (4 * A2 ^ 3 + 27 * B2 ^ 2)) ∧
    (hilbertH108 j108 = 0) := by
  dsimp only [hilbertH108]
  have hr4 : r ^ 4 = 2 * r := by calc r ^ 4 = r ^ 3 * r := by ring
    _ = 2 * r := by rw [hr]
  have hr5 : r ^ 5 = 2 * r ^ 2 := by calc r ^ 5 = r ^ 3 * r ^ 2 := by ring
    _ = 2 * r ^ 2 := by rw [hr]
  have hr6 : r ^ 6 = 4 := by calc r ^ 6 = (r ^ 3) ^ 2 := by ring
    _ = 2 ^ 2 := by rw [hr]
    _ = 4 := by ring
  have hr7 : r ^ 7 = 4 * r := by calc r ^ 7 = r ^ 6 * r := by ring
    _ = 4 * r := by rw [hr6]
  have hr8 : r ^ 8 = 4 * r ^ 2 := by calc r ^ 8 = r ^ 6 * r ^ 2 := by ring
    _ = 4 * r ^ 2 := by rw [hr6]
  refine ⟨?_, ⟨?_, by ring, ?_⟩, ?_, ?_⟩
  · ring_nf; simp only [hr, hr4, hr5, hr6]; ring
  · ring_nf; simp only [hr, hr4]; ring
  · ring_nf; simp only [hr, hr4]; ring
  · ring_nf; simp only [hr, hr4, hr5, hr6, hr7, hr8]; ring
  · ring_nf; simp only [hr, hr4, hr5, hr6]; ring

end B28G_1
