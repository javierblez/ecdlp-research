import Mathlib.Tactic.Ring

namespace B08F_2

/-- Sparse multiplication `(f0 + f1*v + f2*v^2) * (c0 + c1*v)` in `R[v]/(v^3 - ξ)` using only
    5 base multiplications `t0 = f0*c0, t1 = f1*c1, m01 = (f0+f1)*(c0+c1), m20 = f2*c0, m21 = f2*c1`. -/
theorem fp6_sparse_mul_5M {R : Type*} [CommRing R] (xi f0 f1 f2 c0 c1 : R) :
    let t0 := f0 * c0
    let t1 := f1 * c1
    let m01 := (f0 + f1) * (c0 + c1)
    let m20 := f2 * c0
    let m21 := f2 * c1
    (t0 + xi * m21, m01 - t0 - t1, t1 + m20) =
      (f0 * c0 + xi * (f1 * 0 + f2 * c1),
       f0 * c1 + f1 * c0 + xi * f2 * 0,
       f0 * 0 + f1 * c1 + f2 * c0) := by
  dsimp only
  simp only [Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- Subfield-factor annihilation under final exponentiation: any nonzero scaling factor `u`
    belonging to the proper subfield `F_{p^6}^*` (`u^m = 1` where `m = p^6 - 1`) cancels completely
    when raised to any multiple `m * e` (justifying projective/line denominator elimination in Miller loops). -/
theorem final_exp_kills_subfield_factor {M : Type*} [CommMonoid M] (u f : M) (m e : ℕ)
    (hu : u ^ m = 1) :
    (u * f) ^ (m * e) = f ^ (m * e) := by
  rw [mul_pow, pow_mul, hu, one_pow, one_mul]

end B08F_2
