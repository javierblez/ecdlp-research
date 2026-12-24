import Mathlib.Tactic

namespace ECDLP.R391J0

/-- BN prime polynomial `p(u) = 36 u^4 + 36 u^3 + 24 u^2 + 6 u + 1`. -/
def bnPrime {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1

/-- BN prime subgroup order polynomial `r(u) = 36 u^4 + 36 u^3 + 18 u^2 + 6 u + 1`. -/
def bnOrder {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/--
Main theorem `ECDLP.R391J0.H3`: BN Vercauteren Optimal Ate short-vector identity
and divisibility over any `CommRing R`.
Proves both:
1. `(6 * u + 2) + 6 * u^2 - (6 * u^2)^2 + (6 * u^2)^3 = (6 * u^2 - 6 * u + 2) * r(u)`,
2. `r(u) ∣ ((6 * u + 2) + p(u) - p(u)^2 + p(u)^3)`,
establishing that the short vector `(6 u + 2, 1, -1, 1)` lies in the Vercauteren
Optimal Ate lattice `L_r`, yielding a Miller loop of length `|6 u + 2| ≈ r^{1/4}`.
-/
theorem H3 {R : Type*} [CommRing R] (u : R) :
    ((6 * u + 2) + 6 * u ^ 2 - (6 * u ^ 2) ^ 2 + (6 * u ^ 2) ^ 3 =
      (6 * u ^ 2 - 6 * u + 2) * bnOrder u) ∧
    (bnOrder u ∣ ((6 * u + 2) + bnPrime u - bnPrime u ^ 2 + bnPrime u ^ 3)) := by
  constructor
  · dsimp only [bnOrder]
    ring
  · set r : R := bnOrder u
    set s : R := 6 * u ^ 2
    have hp : bnPrime u = r + s := by
      dsimp only [bnPrime, r, bnOrder, s]
      ring
    have hbase : (6 * u + 2) + s - s ^ 2 + s ^ 3 = (6 * u ^ 2 - 6 * u + 2) * r := by
      dsimp only [r, bnOrder, s]
      ring
    refine ⟨(6 * u ^ 2 - 6 * u + 2) + 1 - r - 2 * s + r ^ 2 + 3 * r * s + 3 * s ^ 2, ?_⟩
    rw [hp]
    linear_combination hbase

/--
BN embedding degree `k = 12` cyclotomic divisibility over any `CommRing R`:
`r(u) ∣ (p(u)^4 - p(u)^2 + 1)` (i.e. `r(u) ∣ Φ_12(p(u))`), derived from
`p(u) = r(u) + 6 * u^2` and the exact difference-of-squares factorization
`(6 * u^2)^4 - (6 * u^2)^2 + 1 = (36 * u^4 - 36 * u^3 + 18 * u^2 - 6 * u + 1) * r(u)`.
-/
theorem bn_phi12_divisibility {R : Type*} [CommRing R] (u : R) :
    ((6 * u ^ 2) ^ 4 - (6 * u ^ 2) ^ 2 + 1 =
      (36 * u ^ 4 - 36 * u ^ 3 + 18 * u ^ 2 - 6 * u + 1) * bnOrder u) ∧
    (bnOrder u ∣ (bnPrime u ^ 4 - bnPrime u ^ 2 + 1)) := by
  constructor
  · dsimp only [bnOrder]
    ring
  · set r : R := bnOrder u
    set s : R := 6 * u ^ 2
    have hp : bnPrime u = r + s := by
      dsimp only [bnPrime, r, bnOrder, s]
      ring
    have hbase : s ^ 4 - s ^ 2 + 1 =
        (36 * u ^ 4 - 36 * u ^ 3 + 18 * u ^ 2 - 6 * u + 1) * r := by
      dsimp only [r, bnOrder, s]
      ring
    refine ⟨(36 * u ^ 4 - 36 * u ^ 3 + 18 * u ^ 2 - 6 * u + 1) +
      (r ^ 3 + 4 * r ^ 2 * s + 6 * r * s ^ 2 + 4 * s ^ 3 - r - 2 * s), ?_⟩
    rw [hp]
    linear_combination hbase

/--
Exact Vercauteren Miller-loop quarter-exponent sandwich over `ℤ`:
for every positive BN seed `u ≥ 1`,
`(6 * u)^4 < 36 * r(u) < (6 * u + 2)^4`,
proving that the Optimal Ate Miller loop length `6 * u + 2` satisfies
`6 * u < √6 * r(u)^{1/4} < 6 * u + 2` (within `2` of the optimal `r^{1/φ(12)} = r^{1/4}` scale).
-/
theorem bn_miller_loop_quarter_sandwich (u : ℤ) (hu : 1 ≤ u) :
    (6 * u) ^ 4 < 36 * bnOrder u ∧ 36 * bnOrder u < (6 * u + 2) ^ 4 := by
  dsimp only [bnOrder]
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  have hu3 : 1 ≤ u ^ 3 := by nlinarith
  constructor
  · nlinarith
  · have hdiff : (6 * u + 2) ^ 4 - 36 * (36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1) =
        432 * u ^ 3 + 216 * u ^ 2 - 24 * u - 20 := by ring
    nlinarith

/--
Exact Vercauteren short-vector Euclidean squared norm:
for `c = (6 u + 2, 1, -1, 1)`, `‖c‖₂² = (6 u + 2)^2 + 1^2 + (-1)^2 + 1^2 = 36 u^2 + 24 u + 7`.
-/
theorem bn_vercauteren_vector_norm_sq {R : Type*} [CommRing R] (u : R) :
    (6 * u + 2) ^ 2 + (1 : R) ^ 2 + (-1 : R) ^ 2 + (1 : R) ^ 2 =
      36 * u ^ 2 + 24 * u + 7 := by
  ring

end ECDLP.R391J0
