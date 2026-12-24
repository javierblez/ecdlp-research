import Mathlib.Tactic

/-!
# T-8383 companion: information-theoretic 2-share secrecy for 3-of-n Shamir secret sharing

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R370`
proving `ECDLP.R370.H3`: given any two shares `(x1,y1),(x2,y2)` with
`D12 * inv ≡ 1 (mod r)` where `D12 = x1*x2*(x2-x1)`, and any candidate secret
`a0`, the explicit degree-2 coefficients `(a1*, a2*)` satisfy
`a0 + a1* x_i + a2* x_i^2 ≡ y_i (mod r)` for `i ∈ {1,2}`.
-/

namespace ECDLP.R370

/-- Cleared-denominator common denominator `D12 = x1*x2*(x2 - x1)` for two shares. -/
def secrecyD {R : Type*} [CommRing R] (x1 x2 : R) : R :=
  x1 * x2 * (x2 - x1)

/-- Explicit numerator of the linear coefficient `a1*` for candidate secret `a0`. -/
def secrecyA1Num {R : Type*} [CommRing R] (x1 x2 y1 y2 a0 : R) : R :=
  x2 ^ 2 * (y1 - a0) - x1 ^ 2 * (y2 - a0)

/-- Explicit numerator of the quadratic coefficient `a2*` for candidate secret `a0`. -/
def secrecyA2Num {R : Type*} [CommRing R] (x1 x2 y1 y2 a0 : R) : R :=
  x1 * (y2 - a0) - x2 * (y1 - a0)

/-- **T-8383 target theorem `ECDLP.R370.H3`**: two-share witness
indistinguishability / information-theoretic secrecy.  For ANY candidate
secret `a0` and any two shares `(x1,y1),(x2,y2)`, the explicit coefficients
`a1* = secrecyA1Num * inv` and `a2* = secrecyA2Num * inv` interpolate both
shares modulo `r`. -/
theorem H3 {R : Type*} [CommRing R]
    (r x1 x2 y1 y2 a0 inv : R)
    (hinv : r ∣ (secrecyD x1 x2 * inv - 1)) :
    let a1 : R := secrecyA1Num x1 x2 y1 y2 a0 * inv
    let a2 : R := secrecyA2Num x1 x2 y1 y2 a0 * inv
    r ∣ (a0 + a1 * x1 + a2 * x1 ^ 2 - y1) ∧
    r ∣ (a0 + a1 * x2 + a2 * x2 ^ 2 - y2) := by
  intro a1 a2
  have hN1 : secrecyD x1 x2 * (a0 - y1) +
      secrecyA1Num x1 x2 y1 y2 a0 * x1 +
      secrecyA2Num x1 x2 y1 y2 a0 * x1 ^ 2 = 0 := by
    dsimp only [secrecyD, secrecyA1Num, secrecyA2Num]
    ring
  have hN2 : secrecyD x1 x2 * (a0 - y2) +
      secrecyA1Num x1 x2 y1 y2 a0 * x2 +
      secrecyA2Num x1 x2 y1 y2 a0 * x2 ^ 2 = 0 := by
    dsimp only [secrecyD, secrecyA1Num, secrecyA2Num]
    ring
  have h1eq : a0 + a1 * x1 + a2 * x1 ^ 2 - y1 =
      -(a0 - y1) * (secrecyD x1 x2 * inv - 1) := by
    dsimp only [a1, a2]
    linear_combination inv * hN1
  have h2eq : a0 + a1 * x2 + a2 * x2 ^ 2 - y2 =
      -(a0 - y2) * (secrecyD x1 x2 * inv - 1) := by
    dsimp only [a1, a2]
    linear_combination inv * hN2
  constructor
  · rw [h1eq]
    exact dvd_mul_of_dvd_right hinv (-(a0 - y1))
  · rw [h2eq]
    exact dvd_mul_of_dvd_right hinv (-(a0 - y2))

/-- Integer congruence form of `H3` in `ZMod r`/`[ZMOD r]` notation. -/
theorem H3_int_modEq (r x1 x2 y1 y2 a0 inv : ℤ)
    (hinv : secrecyD x1 x2 * inv ≡ 1 [ZMOD r]) :
    let a1 : ℤ := secrecyA1Num x1 x2 y1 y2 a0 * inv
    let a2 : ℤ := secrecyA2Num x1 x2 y1 y2 a0 * inv
    (a0 + a1 * x1 + a2 * x1 ^ 2) ≡ y1 [ZMOD r] ∧
    (a0 + a1 * x2 + a2 * x2 ^ 2) ≡ y2 [ZMOD r] := by
  intro a1 a2
  have hneg : r ∣ (1 - secrecyD x1 x2 * inv) := Int.modEq_iff_dvd.mp hinv
  have hdiv : r ∣ (secrecyD x1 x2 * inv - 1) := by
    have heq : -(1 - secrecyD x1 x2 * inv) = secrecyD x1 x2 * inv - 1 := by ring
    rw [← heq]
    exact dvd_neg.mpr hneg
  have h := H3 r x1 x2 y1 y2 a0 inv hdiv
  constructor
  · rw [Int.modEq_iff_dvd]
    have heq : (y1 - (a0 + a1 * x1 + a2 * x1 ^ 2)) =
        -(a0 + a1 * x1 + a2 * x1 ^ 2 - y1) := by ring
    rw [heq]
    exact dvd_neg.mpr h.1
  · rw [Int.modEq_iff_dvd]
    have heq : (y2 - (a0 + a1 * x2 + a2 * x2 ^ 2)) =
        -(a0 + a1 * x2 + a2 * x2 ^ 2 - y2) := by ring
    rw [heq]
    exact dvd_neg.mpr h.2

end ECDLP.R370
