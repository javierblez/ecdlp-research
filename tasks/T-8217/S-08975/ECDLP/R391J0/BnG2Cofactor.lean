import Mathlib.Tactic

namespace ECDLP.R391J0

/-- BN prime polynomial `p(u) = 36 u^4 + 36 u^3 + 24 u^2 + 6 u + 1`. -/
def bnP {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1

/-- BN Frobenius trace polynomial `t(u) = 6 u^2 + 1`. -/
def bnT {R : Type*} [CommRing R] (u : R) : R :=
  6 * u ^ 2 + 1

/-- BN prime subgroup order polynomial `r(u) = 36 u^4 + 36 u^3 + 18 u^2 + 6 u + 1`. -/
def bnR {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- BN $D = 3$ CM norm component `y(u) = 6 u^2 + 4 u + 1`. -/
def bnY {R : Type*} [CommRing R] (u : R) : R :=
  6 * u ^ 2 + 4 * u + 1

/-- BN $\mathbb{F}_{p^2}$ Frobenius trace `t_2(u) = t(u)^2 - 2 p(u)`. -/
def bnT2 {R : Type*} [CommRing R] (u : R) : R :=
  bnT u ^ 2 - 2 * bnP u

/-- BN $G_2$ sextic-twist cofactor polynomial `h_2(u) = 36 u^4 + 36 u^3 + 30 u^2 + 6 u + 1`. -/
def bnH2 {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 30 * u ^ 2 + 6 * u + 1

/--
Main theorem `ECDLP.R391J0.H2`: BN $G_2$ sextic-twist trace collapse and exact cofactor
over any `CommRing R`.
Proves simultaneously:
1. `4 * p(u) - t(u)^2 = 3 * y(u)^2` (Cornacchia relation);
2. `t_2(u) + 3 * t(u) * y(u) = 2 * (36 * u^4 + 1)` (sextic-twist trace collapse `t' = 36 u^4 + 1`);
3. `p(u)^2 + 1 - (36 * u^4 + 1) = r(u) * (36 * u^4 + 36 * u^3 + 30 * u^2 + 6 * u + 1)`;
4. `h_2(u) = 2 * p(u) - r(u)`.
-/
theorem H2 {R : Type*} [CommRing R] (u : R) :
    4 * bnP u - bnT u ^ 2 = 3 * bnY u ^ 2 ∧
    bnT2 u + 3 * bnT u * bnY u = 2 * (36 * u ^ 4 + 1) ∧
    bnP u ^ 2 + 1 - (36 * u ^ 4 + 1) = bnR u * bnH2 u ∧
    bnH2 u = 2 * bnP u - bnR u := by
  dsimp only [bnP, bnT, bnR, bnY, bnT2, bnH2]
  exact ⟨by ring, by ring, by ring, by ring⟩

/--
Exact $D = 3$ Cornacchia relation for the BN $G_2$ sextic twist over $\mathbb{F}_{p^2}$:
with `t'(u) = 36 u^4 + 1` and `y'(u) = 36 u^4 + 48 u^3 + 24 u^2 + 8 u + 1`,
`4 * p(u)^2 - t'(u)^2 = 3 * y'(u)^2` and `t_2(u) - t(u) * y(u) = -2 * y'(u)`.
-/
theorem bn_g2_twist_cornacchia {R : Type*} [CommRing R] (u : R) :
    let t' : R := 36 * u ^ 4 + 1
    let y' : R := 36 * u ^ 4 + 48 * u ^ 3 + 24 * u ^ 2 + 8 * u + 1
    4 * bnP u ^ 2 - t' ^ 2 = 3 * y' ^ 2 ∧
    bnT2 u - bnT u * bnY u = -2 * y' := by
  dsimp only [bnP, bnT, bnY, bnT2]
  exact ⟨by ring, by ring⟩

/--
BN cofactor structure and difference-of-squares explanation of `t' = 36 u^4 + 1`:
`r(u) = p(u) + 1 - t(u)`, `h_2(u) = p(u) + t(u) - 1`, `h_2(u) - r(u) = 12 * u^2`,
`h_2(u) + r(u) = 2 * p(u)`, and `r(u) * h_2(u) = p(u)^2 - (t(u) - 1)^2`.
-/
theorem bn_cofactor_structure {R : Type*} [CommRing R] (u : R) :
    bnR u = bnP u + 1 - bnT u ∧
    bnH2 u = bnP u + bnT u - 1 ∧
    bnH2 u - bnR u = 12 * u ^ 2 ∧
    bnH2 u + bnR u = 2 * bnP u ∧
    bnR u * bnH2 u = bnP u ^ 2 - (bnT u - 1) ^ 2 := by
  dsimp only [bnP, bnT, bnR, bnH2]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/--
BN $\mathbb{F}_{p^2}$ trace-discriminant doubling:
`4 * p(u)^2 - t_2(u)^2 = 3 * (t(u) * y(u))^2`.
-/
theorem bn_fp2_trace_doubling {R : Type*} [CommRing R] (u : R) :
    4 * bnP u ^ 2 - bnT2 u ^ 2 = 3 * (bnT u * bnY u) ^ 2 := by
  dsimp only [bnP, bnT, bnY, bnT2]
  ring

end ECDLP.R391J0
