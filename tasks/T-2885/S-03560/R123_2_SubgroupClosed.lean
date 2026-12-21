import Mathlib

namespace T0001_R123_2

/-- `n`-torsion subgroup closure in any `AddCommGroup`:
the kernel `E[n] = {P : G | n • P = 0}` is closed under addition and negation. -/
theorem ker_nsmul_closed {G : Type*} [AddCommGroup G] (P Q : G) (n : ℕ)
    (hP : n • P = 0) (hQ : n • Q = 0) :
    n • (P + Q) = 0 ∧ n • (-P) = 0 := by
  constructor
  · rw [smul_add, hP, hQ, add_zero]
  · rw [smul_neg, hP, neg_zero]

/-- Endomorphism preservation of `n`-torsion: any `AddMonoidHom` `φ : G →+ G` maps `E[n]` into `E[n]`. -/
theorem endomorphism_preserves_torsion {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) (n : ℕ)
    (hP : n • P = 0) :
    n • (φ P) = 0 := by
  rw [← map_nsmul, hP, map_zero]

end T0001_R123_2
