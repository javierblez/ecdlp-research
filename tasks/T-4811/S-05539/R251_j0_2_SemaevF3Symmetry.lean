import Mathlib.Tactic

namespace ECDLP.R251J0

/-- Full S_3 permutation symmetry of Semaev's 3rd summation polynomial `f_3(x1, x2, x3)` on j=0 curves:
    invariance under the transpositions `(x1 <-> x2)` and `(x2 <-> x3)` generates all of `S_3`. -/
theorem semaev_f3_j0_s3_symmetry {R : Type*} [CommRing R]
    (x1 x2 x3 b : R) :
    let f3 := fun u v w : R =>
      (u - v) ^ 2 * w ^ 2 - 2 * (u * v * (u + v) + 2 * b) * w + (u ^ 2 * v ^ 2 - 4 * b * (u + v))
    (f3 x1 x2 x3 = f3 x2 x1 x3) ∧ (f3 x1 x2 x3 = f3 x1 x3 x2) := by
  dsimp only
  refine ⟨?_, ?_⟩ <;> ring

end ECDLP.R251J0
