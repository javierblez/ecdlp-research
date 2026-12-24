import Mathlib

/-!
# T-7969 companion: BN254 parameter identities, embedding degree, and CM endomorphism

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the algebraic core of
the Ethereum BN254 (alt_bn128) verifier:

1. `bn_trace_order`: `bnR x = bnP x + 1 - (6 x^2 + 1)`;
2. `bn_ate_scalar_dvd`: `bnR x ∣ (6 x + 2) + bnP x - (bnP x)^2 + (bnP x)^3`;
3. `bn_phi12_dvd`: `bnR x ∣ (bnP x)^4 - (bnP x)^2 + 1`;
4. `bn_p12_minus_one_dvd`: `(bnP x)^4 - (bnP x)^2 + 1 ∣ (bnP x)^12 - 1`;
5. `bn_twist_cm_endomorphism`: `β^3 = 1` is an endomorphism of `y^2 = x^3 + 3`;
6. `bn_twist_frobenius_preserves`: twist Frobenius coordinate identity under
   `c^3 = d^2 = rho` (and `rho * b'^p = b'`).
-/

namespace BN254Verifier

/-- BN254 base-field polynomial `36 x^4 + 36 x^3 + 24 x^2 + 6 x + 1`. -/
def bnP (x : ℤ) : ℤ := 36 * x ^ 4 + 36 * x ^ 3 + 24 * x ^ 2 + 6 * x + 1

/-- BN254 subgroup-order polynomial `36 x^4 + 36 x^3 + 18 x^2 + 6 x + 1`. -/
def bnR (x : ℤ) : ℤ := 36 * x ^ 4 + 36 * x ^ 3 + 18 * x ^ 2 + 6 * x + 1

/-- BN254 trace `6 x^2 + 1`. -/
def bnT (x : ℤ) : ℤ := 6 * x ^ 2 + 1

/-- Exact trace/order relation `bnR x = bnP x + 1 - bnT x`. -/
theorem bn_trace_order (x : ℤ) : bnR x = bnP x + 1 - bnT x := by
  dsimp only [bnR, bnP, bnT]
  ring

/-- Optimal Ate loop scalar divisibility:
`bnR x ∣ (6 x + 2) + bnP x - (bnP x)^2 + (bnP x)^3`. -/
theorem bn_ate_scalar_dvd (x : ℤ) :
    bnR x ∣ (6 * x + 2) + bnP x - (bnP x) ^ 2 + (bnP x) ^ 3 := by
  refine ⟨1296 * x ^ 8 + 2592 * x ^ 7 + 3240 * x ^ 6 + 2376 * x ^ 5 +
    1224 * x ^ 4 + 360 * x ^ 3 + 66 * x ^ 2 + 3, ?_⟩
  dsimp only [bnR, bnP]
  ring

/-- Twelfth cyclotomic polynomial divisibility:
`bnR x ∣ (bnP x)^4 - (bnP x)^2 + 1`. -/
theorem bn_phi12_dvd (x : ℤ) :
    bnR x ∣ (bnP x) ^ 4 - (bnP x) ^ 2 + 1 := by
  refine ⟨46656 * x ^ 12 + 139968 * x ^ 11 + 241056 * x ^ 10 +
    272160 * x ^ 9 + 225504 * x ^ 8 + 138672 * x ^ 7 + 65448 * x ^ 6 +
    23112 * x ^ 5 + 6264 * x ^ 4 + 1188 * x ^ 3 + 174 * x ^ 2 + 6 * x + 1, ?_⟩
  dsimp only [bnR, bnP]
  ring

/-- Embedding-degree-12 consequence: `(bnP x)^4 - (bnP x)^2 + 1` divides
`(bnP x)^12 - 1`. -/
theorem bn_p12_minus_one_dvd (x : ℤ) :
    ((bnP x) ^ 4 - (bnP x) ^ 2 + 1) ∣ (bnP x) ^ 12 - 1 := by
  refine ⟨((bnP x) ^ 2 - 1) * ((bnP x) ^ 2 + 1) * ((bnP x) ^ 4 + (bnP x) ^ 2 + 1), ?_⟩
  ring

/-- `j = 0` curve `y^2 = x^3 + 3` cube-root endomorphism: if `β^3 = 1`, then
`(β x, y)` lies on the same curve. -/
theorem bn_twist_cm_endomorphism {R : Type*} [CommRing R] (β x y : R)
    (hβ : β ^ 3 = 1) (hpt : y ^ 2 = x ^ 3 + 3) :
    y ^ 2 = (β * x) ^ 3 + 3 := by
  rw [mul_pow, hβ, one_mul]
  exact hpt

/-- Twist Frobenius coordinate preservation: for a twist `y^2 = x^3 + b'`,
the map `(x,y) -> (c \bar x, d \bar y)` preserves the equation whenever
`c^3 = ρ`, `d^2 = ρ`, and `ρ * b'^p = b'`. -/
theorem bn_twist_frobenius_preserves {R : Type*} [CommRing R]
    (c d rho bp bConj xConj yConj : R)
    (hc : c ^ 3 = rho) (hd : d ^ 2 = rho)
    (hb : rho * bp = bConj) (hbar : yConj ^ 2 = xConj ^ 3 + bp) :
    (d * yConj) ^ 2 = (c * xConj) ^ 3 + bConj := by
  rw [mul_pow, mul_pow, hd, hc, hbar, mul_add, hb]

end BN254Verifier
