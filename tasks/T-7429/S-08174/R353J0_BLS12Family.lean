import Mathlib.Tactic

namespace ECDLP.R353J0

/-- `blsP3 u = 3 p(u) = (u - 1)^2 (u^4 - u^2 + 1) + 3u` for the BLS12 family. -/
def blsP3 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) + 3 * u

/-- BLS12 Frobenius trace `t(u) = u + 1`. -/
def blsT (u : ℤ) : ℤ :=
  u + 1

/-- BLS12 subgroup-order polynomial `r(u) = u^4 - u^2 + 1`. -/
def blsR (u : ℤ) : ℤ :=
  u ^ 4 - u ^ 2 + 1

/-- Explicit quotient for `((3p)^4 - 9(3p)^2 + 81) / r`. -/
def blsPhiQuot (u : ℤ) : ℤ :=
  u ^ 20 - 8 * u ^ 19 + 25 * u ^ 18 - 32 * u ^ 17 -
  8 * u ^ 16 + 76 * u ^ 15 - 93 * u ^ 14 + 36 * u ^ 13 +
  51 * u ^ 12 - 112 * u ^ 11 + 86 * u ^ 10 - 16 * u ^ 9 -
  24 * u ^ 8 + 84 * u ^ 7 - 90 * u ^ 6 + 28 * u ^ 5 -
  14 * u ^ 4 - 38 * u ^ 3 + 70 * u ^ 2 - 14 * u + 73

/-- The BLS12 order/cofactor relation `3(p + 1 - t) = (u - 1)^2 r(u)`,
written in terms of `3p = blsP3`. -/
theorem bls_order_cofactor (u : ℤ) :
    blsP3 u + 3 - 3 * blsT u = (u - 1) ^ 2 * blsR u := by
  unfold blsP3 blsT blsR
  ring

/-- The BLS12 CM norm identity `12p = 3t^2 + ((u - 1)(2u^2 - 1))^2`. -/
theorem bls_cm_norm (u : ℤ) :
    4 * blsP3 u =
      3 * blsT u ^ 2 + ((u - 1) * (2 * u ^ 2 - 1)) ^ 2 := by
  unfold blsP3 blsT
  ring

/-- The cyclotomic divisibility
`r(u) | ((3p)^4 - 9(3p)^2 + 81)` with explicit quotient `blsPhiQuot`. -/
theorem bls_phi12_dvd (u : ℤ) :
    blsR u ∣ (blsP3 u ^ 4 - 9 * blsP3 u ^ 2 + 81) := by
  refine ⟨blsPhiQuot u, ?_⟩
  unfold blsP3 blsR blsPhiQuot
  ring

/-- `ECDLP.R353J0.H2`: BLS12 cofactor/order relation, CM norm identity, and
explicit cyclotomic divisibility. -/
theorem H2 (u : ℤ) :
    blsP3 u + 3 - 3 * blsT u = (u - 1) ^ 2 * blsR u ∧
    4 * blsP3 u =
      3 * blsT u ^ 2 + ((u - 1) * (2 * u ^ 2 - 1)) ^ 2 ∧
    blsR u ∣ (blsP3 u ^ 4 - 9 * blsP3 u ^ 2 + 81) := by
  exact ⟨bls_order_cofactor u, bls_cm_norm u, bls_phi12_dvd u⟩

end ECDLP.R353J0
