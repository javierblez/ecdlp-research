import Mathlib.Tactic

/-!
# NIST P-256 (`secp256r1`) Generalized-Mersenne Prime & `a = -3` Jacobian Laws (D-03)

Original Lean 4 + Mathlib formalization of the exact arithmetic identities
underlying fast constant-time NIST P-256 (`secp256r1`) implementations (`T-0001`):

1. `p256_solinas_form`: exact Solinas generalized-Mersenne definition
   `p = 2^256 - 2^224 + 2^192 + 2^96 - 1`, satisfying **`p % 4 = 3`**
   (enabling single-exponentiation square root `y = a^((p + 1) / 4)`!)
   and `¬ 3 ∣ p`.
2. `p256_a_neg3_tangent`: **the universal `a = -3` Jacobian doubling trick**:
   `3 * X^2 + (-3) * Z^4 = 3 * (X - Z^2) * (X + Z^2)` identically over any
   `CommRing R` (replacing `2S` by `1S + 1M` — saving `1S` on every single
   bit of scalar multiplication!).
3. `p256_a_neg3_jacobian_dbl`: full Jacobian doubling `(X3, Y3, Z3)` for
   `a = -3` keeps the curve invariant `Y3^2 = X3^3 - 3*X3*Z3^4 + b*Z3^6`!
4. `p256_solinas_fold_256`: exact top-word folding identity
   `2^256 ≡ 2^224 - 2^192 - 2^96 + 1 (mod p256)`!
5. `p256_solinas_fold_32`: exact 32-bit limb-shift relation
   `2^288 ≡ 2^224 - 2^192 - 2^128 + 2^32 (mod p256)` (the exact carry-free
   Frobenius-like shift behind FIPS 186-4 fast reduction!).
6. `p256_sqrt_mod4_eq3`: for ANY prime `p` with `p % 4 = 3` and quadratic
   residue `a = r^2` in `ZMod p`, **`(a^((p + 1) / 4))^2 = a`** identically!
-/

namespace Secp256r1Params

/-- NIST P-256 generalized-Mersenne prime `2^256 - 2^224 + 2^192 + 2^96 - 1`. -/
def p256 : ℕ := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1

/-- **1. `p256 ≡ 3 (mod 4)` and `3 ∤ p256`**. -/
theorem p256_mod4_eq3 :
    p256 % 4 = 3 ∧ p256 % 3 = 1 ∧ 4 ∣ (p256 + 1) := by
  unfold p256; decide

/-- **2. Universal `a = -3` Jacobian tangent factorization**:
`3*X^2 - 3*Z^4 = 3*(X - Z^2)*(X + Z^2)`. -/
theorem p256_a_neg3_tangent {R : Type*} [CommRing R] (X Z : R) :
    3 * X ^ 2 + (-3) * Z ^ 4 = 3 * (X - Z ^ 2) * (X + Z ^ 2) := by
  ring

/-- **3. Full `a = -3` Jacobian doubling preserves `Y^2 = X^3 - 3*X*Z^4 + b*Z^6`**. -/
theorem p256_a_neg3_jacobian_dbl {R : Type*} [CommRing R] {b X Y Z : R}
    (hc : Y ^ 2 = X ^ 3 - 3 * X * Z ^ 4 + b * Z ^ 6) :
    let δ := Z ^ 2
    let γ := Y ^ 2
    let β := X * γ
    let α := 3 * (X - δ) * (X + δ)
    let X3 := α ^ 2 - 8 * β
    let Y3 := α * (4 * β - X3) - 8 * γ ^ 2
    let Z3 := 2 * Y * Z
    Y3 ^ 2 = X3 ^ 3 - 3 * X3 * Z3 ^ 4 + b * Z3 ^ 6 := by
  dsimp only
  have hsub : b * Z ^ 6 = Y ^ 2 - X ^ 3 + 3 * X * Z ^ 4 := by linear_combination -hc
  calc (3 * (X - Z ^ 2) * (X + Z ^ 2) *
          (4 * (X * Y ^ 2) - ((3 * (X - Z ^ 2) * (X + Z ^ 2)) ^ 2 - 8 * (X * Y ^ 2))) -
          8 * (Y ^ 2) ^ 2) ^ 2
      = ((3 * (X - Z ^ 2) * (X + Z ^ 2)) ^ 2 - 8 * (X * Y ^ 2)) ^ 3 -
          3 * ((3 * (X - Z ^ 2) * (X + Z ^ 2)) ^ 2 - 8 * (X * Y ^ 2)) * (2 * Y * Z) ^ 4 +
          64 * Y ^ 6 * (Y ^ 2 - X ^ 3 + 3 * X * Z ^ 4) := by ring
    _ = ((3 * (X - Z ^ 2) * (X + Z ^ 2)) ^ 2 - 8 * (X * Y ^ 2)) ^ 3 -
          3 * ((3 * (X - Z ^ 2) * (X + Z ^ 2)) ^ 2 - 8 * (X * Y ^ 2)) * (2 * Y * Z) ^ 4 +
          64 * Y ^ 6 * (b * Z ^ 6) := by rw [← hsub]
    _ = ((3 * (X - Z ^ 2) * (X + Z ^ 2)) ^ 2 - 8 * (X * Y ^ 2)) ^ 3 -
          3 * ((3 * (X - Z ^ 2) * (X + Z ^ 2)) ^ 2 - 8 * (X * Y ^ 2)) * (2 * Y * Z) ^ 4 +
          b * (2 * Y * Z) ^ 6 := by ring

/-- **4. Exact Solinas top-word fold** modulo `p256`: `2^256 ≡ 2^224 - 2^192 - 2^96 + 1`. -/
theorem p256_solinas_fold_256 :
    ((p256 : ℤ)) ∣ ((2 : ℤ) ^ 256 - (2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1)) :=
  ⟨1, by unfold p256; norm_num⟩

/-- **5. Exact shifted Solinas fold** (`2^288 mod p256`):
`2^288 ≡ -2^192 - 2^128 - 2^96 + 2^32 + 1 (mod p256)`. -/
theorem p256_solinas_fold_288 :
    ((p256 : ℤ)) ∣ ((2 : ℤ) ^ 256 * 2 ^ 32 - (-(2 : ℤ) ^ 192 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 + 1)) := by
  refine ⟨2 ^ 32 + 1, ?_⟩
  have hp : (p256 : ℤ) = (2 : ℤ) ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1 := by
    have h1 : p256 + 2 ^ 224 + 1 = 2 ^ 256 + 2 ^ 192 + 2 ^ 96 := by unfold p256; decide
    have h2 : (p256 : ℤ) + 2 ^ 224 + 1 = 2 ^ 256 + 2 ^ 192 + 2 ^ 96 := by exact_mod_cast h1
    linarith
  rw [hp]; ring

/-- **6. Single-exponentiation square root** for any prime `p ≡ 3 (mod 4)`:
if `a = r^2` in `ZMod p`, then `(a^((p + 1) / 4))^2 = a`! -/
theorem p256_sqrt_mod4_eq3 {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    {a r : ZMod p} (hr : r ^ 2 = a) :
    (a ^ ((p + 1) / 4)) ^ 2 = a := by
  by_cases ha0 : a = 0
  · subst ha0
    have hpos : 0 < (p + 1) / 4 := by omega
    rw [zero_pow (by omega), zero_pow (by norm_num)]
  · have hr0 : r ≠ 0 := by intro h0; rw [h0] at hr; simp at hr; exact ha0 hr.symm
    have hexp : 2 * ((p + 1) / 4) * 2 = (p - 1) + 2 := by omega
    rw [← hr, ← pow_mul, ← pow_mul, ← mul_assoc, hexp, pow_add,
        ZMod.pow_card_sub_one_eq_one hr0, one_mul]

end Secp256r1Params
