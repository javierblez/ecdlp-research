import Mathlib.Tactic.Ring

namespace B15D_1

def cMul {R : Type*} [CommRing R] (xi : R) (x y : R × R × R) : R × R × R :=
  (x.1 * y.1 + xi * (x.2.1 * y.2.2 + x.2.2 * y.2.1),
   x.1 * y.2.1 + x.2.1 * y.1 + xi * x.2.2 * y.2.2,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1)

/-- Chung-Hasan (2007) `SQR3` squaring in `R[v]/(v^3 - ξ)` (used for `F_{p^6}/F_{p^2}` in
    `blst`, `arkworks`, and `gnark`): uses only 3 squarings `s0, s2, s4` and 2 multiplications
    `s1, s3` to match exact `cMul xi a a` over ANY `CommRing R`. -/
theorem chung_hasan_sqr3 {R : Type*} [CommRing R] (xi a0 a1 a2 : R) :
    let s0 := a0 ^ 2
    let s1 := 2 * a0 * a1
    let s2 := (a0 - a1 + a2) ^ 2
    let s3 := 2 * a1 * a2
    let s4 := a2 ^ 2
    (s0 + xi * s3, s1 + xi * s4, s1 + s2 + s3 - s0 - s4) =
      cMul xi (a0, a1, a2) (a0, a1, a2) := by
  unfold cMul
  dsimp only
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Alternative Chung-Hasan `SQR2` Karatsuba squaring using 5 squarings (zero non-squaring muls):
    `(a0 + a1 + a2)^2` and `(a0 - a1 + a2)^2` recover `s1 + s3` cleanly in characteristic ≠ 2. -/
theorem chung_hasan_sum_diff_sq {R : Type*} [CommRing R] (a0 a1 a2 : R) :
    (a0 + a1 + a2) ^ 2 - (a0 - a1 + a2) ^ 2 = 4 * a1 * (a0 + a2) ∧
    (a0 + a1 + a2) ^ 2 + (a0 - a1 + a2) ^ 2 = 2 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + 2 * a0 * a2) := by
  exact ⟨by ring, by ring⟩

end B15D_1
