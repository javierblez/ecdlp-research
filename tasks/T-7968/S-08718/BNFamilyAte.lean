import Mathlib

/-!
# T-7968: Barreto-Naehrig (BN) Polynomial Family, Optimal Ate Loop Length, Phi_12(p) & G2 Twist Divisibility

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only) over any
commutative ring `[CommRing R]` for the Barreto-Naehrig `j = 0` pairing-friendly curve family:
  * `p(x) = 36 x^4 + 36 x^3 + 24 x^2 + 6 x + 1`
  * `r(x) = 36 x^4 + 36 x^3 + 18 x^2 + 6 x + 1`
  * `t(x) = 6 x^2 + 1`
  * `y(x) = 6 x^2 + 4 x + 1`

Theorems proved:
1. `bn_order_and_cm_norm`: `p(x) + 1 - t(x) = r(x)` and the `D = 3` CM norm equation
   `4 * p(x) - t(x)^2 = 3 * y(x)^2`.
2. `bn_optimal_ate_div`: Vercauteren Optimal Ate loop length `s = 6x + 2` satisfies
   `r(x) ∣ ((6x + 2) + p(x) - p(x)^2 + p(x)^3)` with exact explicit quotient.
3. `bn_phi12_div`, `bn_p6_plus_one_div`, `bn_p12_sub_one_div`: embedding degree `k = 12`
   cyclotomic divisibility `r(x) ∣ (p(x)^4 - p(x)^2 + 1)`, `r(x) ∣ (p(x)^6 + 1)`,
   and `r(x) ∣ (p(x)^12 - 1)`.
4. `bn_f2_trace_order_div`: over `F_{p^2}`, the Frobenius trace `t_2(x) = t(x)^2 - 2 * p(x)`
   satisfies `p(x)^2 + 1 - t_2(x) = (p(x) + 1 - t(x)) * (p(x) + 1 + t(x)) = r(x) * (p(x) + 1 + t(x))`,
   so `r(x) ∣ (p(x)^2 + 1 - t_2(x))` and `r(x) ∣ ((p(x) + 1 - t(x)) * (p(x) + 1 + t(x)))`.
5. `bn_sextic_twist_cm_norm` & `bn_sextic_twist_cofactor_div`: over `F_{p^2}`, `y_2 = t * y`
   satisfies `4 * p^2 - t_2^2 = 3 * y_2^2`, the sextic twist trace `t_sextic(x) = 36 x^4 + 1`
   satisfies `2 * t_sextic = t_2 + 3 * y_2`, and the sextic twist order satisfies the exact
   cofactor factorization `p^2 + 1 - t_sextic = r * h_2` where `h_2 = 2p - r = p + t - 1`.
6. `bn_j0_cm_endomorphism`: for any `β` with `β^3 = 1`, `(β * X, Y)` preserves `Y^2 = X^3 + b`.
-/

namespace BNFamilyAte

section BNPolynomials

variable {R : Type*} [CommRing R]

/-- BN prime modulus polynomial `p(x) = 36 x^4 + 36 x^3 + 24 x^2 + 6 x + 1`. -/
def bnP (x : R) : R :=
  36 * x ^ 4 + 36 * x ^ 3 + 24 * x ^ 2 + 6 * x + 1

/-- BN prime subgroup order polynomial `r(x) = 36 x^4 + 36 x^3 + 18 x^2 + 6 x + 1`. -/
def bnR (x : R) : R :=
  36 * x ^ 4 + 36 * x ^ 3 + 18 * x ^ 2 + 6 * x + 1

/-- BN Frobenius trace polynomial `t(x) = 6 x^2 + 1`. -/
def bnT (x : R) : R :=
  6 * x ^ 2 + 1

/-- BN CM norm cofactor polynomial `y(x) = 6 x^2 + 4 x + 1` for `4p - t^2 = 3y^2`. -/
def bnY (x : R) : R :=
  6 * x ^ 2 + 4 * x + 1

/-- Frobenius trace over `F_{p^2}`: `t_2(x) = t(x)^2 - 2 * p(x)`. -/
def bnT2 (x : R) : R :=
  bnT x ^ 2 - 2 * bnP x

/-- CM norm partner over `F_{p^2}`: `y_2(x) = t(x) * y(x)`. -/
def bnY2 (x : R) : R :=
  bnT x * bnY x

/-- Sextic-twist Frobenius trace over `F_{p^2}`: `t_sextic(x) = 36 x^4 + 1 = (t_2 + 3 y_2) / 2`. -/
def bnTSextic (x : R) : R :=
  36 * x ^ 4 + 1

/-- Exact `G_2` sextic-twist cofactor polynomial `h_2(x) = 36 x^4 + 36 x^3 + 30 x^2 + 6 x + 1`. -/
def bnH2 (x : R) : R :=
  36 * x ^ 4 + 36 * x ^ 3 + 30 * x ^ 2 + 6 * x + 1

/-- **BN group order and `D = 3` CM norm equation**:
`p(x) + 1 - t(x) = r(x)` and `4 * p(x) - t(x)^2 = 3 * y(x)^2`. -/
theorem bn_order_and_cm_norm (x : R) :
    bnP x + 1 - bnT x = bnR x ∧ 4 * bnP x - bnT x ^ 2 = 3 * bnY x ^ 2 := by
  dsimp only [bnP, bnR, bnT, bnY]
  constructor <;> ring

/-- Exact congruence identity `p(x) - 6 x^2 = r(x)` (so `p(x) ≡ 6 x^2 (mod r(x))`). -/
theorem bn_p_sub_r (x : R) : bnP x - bnR x = 6 * x ^ 2 := by
  dsimp only [bnP, bnR]
  ring

/-- **Vercauteren Optimal Ate loop length divisibility**:
with loop parameter `s = 6 x + 2`, `r(x)` divides `(6x + 2) + p(x) - p(x)^2 + p(x)^3`. -/
theorem bn_optimal_ate_div (x : R) :
    bnR x ∣ ((6 * x + 2) + bnP x - bnP x ^ 2 + bnP x ^ 3) := by
  refine ⟨3 + 66 * x ^ 2 + 360 * x ^ 3 + 1224 * x ^ 4 + 2376 * x ^ 5 +
    3240 * x ^ 6 + 2592 * x ^ 7 + 1296 * x ^ 8, ?_⟩
  dsimp only [bnP, bnR]
  ring

/-- **Embedding degree `k = 12` cyclotomic divisibility**:
`r(x)` divides `Φ_12(p(x)) = p(x)^4 - p(x)^2 + 1`. -/
theorem bn_phi12_div (x : R) :
    bnR x ∣ (bnP x ^ 4 - bnP x ^ 2 + 1) := by
  refine ⟨1 + 6 * x + 174 * x ^ 2 + 1188 * x ^ 3 + 6264 * x ^ 4 +
    23112 * x ^ 5 + 65448 * x ^ 6 + 138672 * x ^ 7 + 225504 * x ^ 8 +
    272160 * x ^ 9 + 241056 * x ^ 10 + 139968 * x ^ 11 + 46656 * x ^ 12, ?_⟩
  dsimp only [bnP, bnR]
  ring

/-- Corollary: `r(x) ∣ (p(x)^6 + 1)`. -/
theorem bn_p6_plus_one_div (x : R) :
    bnR x ∣ (bnP x ^ 6 + 1) := by
  have h1 : (bnP x ^ 4 - bnP x ^ 2 + 1) ∣ (bnP x ^ 6 + 1) :=
    ⟨bnP x ^ 2 + 1, by ring⟩
  exact dvd_trans (bn_phi12_div x) h1

/-- Corollary: `r(x) ∣ (p(x)^12 - 1)`. -/
theorem bn_p12_sub_one_div (x : R) :
    bnR x ∣ (bnP x ^ 12 - 1) := by
  have h1 : (bnP x ^ 6 + 1) ∣ (bnP x ^ 12 - 1) :=
    ⟨bnP x ^ 6 - 1, by ring⟩
  exact dvd_trans (bn_p6_plus_one_div x) h1

/-- **Quadratic-extension curve order factorization & divisibility**:
on `F_{p^2}`, `t_2(x) = t(x)^2 - 2 * p(x)` satisfies
`p(x)^2 + 1 - t_2(x) = (p(x) + 1 - t(x)) * (p(x) + 1 + t(x)) = r(x) * (p(x) + 1 + t(x))`,
and hence `r(x) ∣ (p(x)^2 + 1 - t_2(x))` and `r(x) ∣ ((p(x) + 1 - t(x)) * (p(x) + 1 + t(x)))`. -/
theorem bn_f2_trace_order_div (x : R) :
    bnP x ^ 2 + 1 - bnT2 x = (bnP x + 1 - bnT x) * (bnP x + 1 + bnT x) ∧
    bnP x ^ 2 + 1 - bnT2 x = bnR x * (bnP x + 1 + bnT x) ∧
    bnR x ∣ (bnP x ^ 2 + 1 - bnT2 x) ∧
    bnR x ∣ ((bnP x + 1 - bnT x) * (bnP x + 1 + bnT x)) := by
  have hfac : bnP x ^ 2 + 1 - bnT2 x = (bnP x + 1 - bnT x) * (bnP x + 1 + bnT x) := by
    dsimp only [bnT2]
    ring
  have hord : bnP x + 1 - bnT x = bnR x := (bn_order_and_cm_norm x).1
  have hmul : bnP x ^ 2 + 1 - bnT2 x = bnR x * (bnP x + 1 + bnT x) := by
    rw [hfac, hord]
  refine ⟨hfac, hmul, ⟨bnP x + 1 + bnT x, hmul⟩, ⟨bnP x + 1 + bnT x, ?_⟩⟩
  rw [hord]

/-- **CM norm identity over `F_{p^2}` and sextic-twist trace relation**:
`4 * p(x)^2 - t_2(x)^2 = 3 * y_2(x)^2` and `2 * t_sextic(x) = t_2(x) + 3 * y_2(x)`. -/
theorem bn_sextic_twist_cm_norm (x : R) :
    4 * bnP x ^ 2 - bnT2 x ^ 2 = 3 * bnY2 x ^ 2 ∧
    2 * bnTSextic x = bnT2 x + 3 * bnY2 x := by
  dsimp only [bnP, bnT, bnY, bnT2, bnY2, bnTSextic]
  constructor <;> ring

/-- **Exact BN `G_2` sextic-twist order and cofactor divisibility**:
the sextic twist `E'(F_{p^2})` with trace `t_sextic(x) = 36 x^4 + 1` has exact order
`p(x)^2 + 1 - t_sextic(x) = r(x) * h_2(x)` where `h_2(x) = 2 * p(x) - r(x) = p(x) + t(x) - 1`,
proving `r(x) ∣ (p(x)^2 + 1 - t_sextic(x))`. -/
theorem bn_sextic_twist_cofactor_div (x : R) :
    bnH2 x = 2 * bnP x - bnR x ∧
    bnH2 x = bnP x + bnT x - 1 ∧
    bnP x ^ 2 + 1 - bnTSextic x = bnR x * bnH2 x ∧
    bnR x ∣ (bnP x ^ 2 + 1 - bnTSextic x) := by
  have h1 : bnH2 x = 2 * bnP x - bnR x := by dsimp only [bnH2, bnP, bnR]; ring
  have h2 : bnH2 x = bnP x + bnT x - 1 := by dsimp only [bnH2, bnP, bnT]; ring
  have h3 : bnP x ^ 2 + 1 - bnTSextic x = bnR x * bnH2 x := by
    dsimp only [bnP, bnTSextic, bnR, bnH2]; ring
  exact ⟨h1, h2, h3, ⟨bnH2 x, h3⟩⟩

/-- **`j = 0` CM endomorphism invariance**: for any cube root of unity `β^3 = 1`,
`(β * X, Y)` preserves `Y^2 = X^3 + b`. -/
theorem bn_j0_cm_endomorphism (β b X Y : R) (hβ : β ^ 3 = 1) (hpt : Y ^ 2 = X ^ 3 + b) :
    Y ^ 2 = (β * X) ^ 3 + b := by
  rw [mul_pow, hβ, one_mul]
  exact hpt

end BNPolynomials

end BNFamilyAte
