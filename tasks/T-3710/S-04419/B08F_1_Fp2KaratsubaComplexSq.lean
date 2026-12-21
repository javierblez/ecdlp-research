import Mathlib.Tactic.Ring

namespace B08F_1

/-- Exact multiplication in `R[u] / (u^2 + 1)` (used for `F_{p^2}` on BLS12-381 and BN254). -/
def fp2Mul {R : Type*} [CommRing R] (a b : R × R) : R × R :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- 3-multiplication Karatsuba formula in `F_{p^2}`: only 3 base multiplications `m0, m1, m2`. -/
theorem fp2_karatsuba_3M {R : Type*} [CommRing R] (a b : R × R) :
    let m0 := a.1 * b.1
    let m1 := a.2 * b.2
    let m2 := (a.1 + a.2) * (b.1 + b.2)
    (m0 - m1, m2 - m0 - m1) = fp2Mul a b := by
  unfold fp2Mul
  dsimp only
  exact Prod.ext (by ring) (by ring)

/-- 2-multiplication complex squaring in `F_{p^2}`: `(a0, a1)^2 = ((a0+a1)*(a0-a1), 2*a0*a1)`. -/
theorem fp2_complex_squaring_2M {R : Type*} [CommRing R] (a : R × R) :
    ((a.1 + a.2) * (a.1 - a.2), 2 * a.1 * a.2) = fp2Mul a a := by
  unfold fp2Mul
  simp only [Prod.mk.injEq]
  exact ⟨by ring, by ring⟩

/-- BLS12-381 quadratic non-residue `ξ = 1 + u` multiplication is multiplication-free
    `(a0 - a1, a0 + a1)` and scales the `F_{p^2}` norm `a0^2 + a1^2` by exactly `2`. -/
theorem fp2_mul_by_xi_1_plus_u {R : Type*} [CommRing R] (a : R × R) :
    fp2Mul a (1, 1) = (a.1 - a.2, a.1 + a.2) ∧
    (a.1 - a.2) ^ 2 + (a.1 + a.2) ^ 2 = 2 * (a.1 ^ 2 + a.2 ^ 2) := by
  unfold fp2Mul
  refine ⟨?_, by ring⟩
  simp only [Prod.mk.injEq]
  exact ⟨by ring, by ring⟩

end B08F_1
