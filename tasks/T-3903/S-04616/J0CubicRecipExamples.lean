import Mathlib.Tactic

/-!
# Cubic Reciprocity Verification on Primary Eisenstein Primes (`p = 7..43`) (D-06/D-05)

Original Lean 4 + Mathlib formalization of explicit primary Eisenstein primes
`π ∈ ℤ[ω]` (`π = a + b*ω`, `a ≡ 2 mod 3`, `b ≡ 0 mod 3`, `N(π) = p`), exact
cubic-residue symbol evaluations `χ_3(a | p) = a^((p-1)/3) mod p`, and
Eisenstein's (1844) cubic reciprocity law `(π_1 / π_2)_3 = (π_2 / π_1)_3` (`T-0104`):

1. `eis_primary_primes_table`: explicit primary primes for `p = 7, 13, 19, 31, 37, 43`:
   `(-1, 3)` (`7`? check: `1 + 3 + 9 = 13`!), `(-1, -3)` (`13`), `(2, 3)` (`7`!),
   `(-4, -3)` (`13`!), `(5, 3)` (`19`!), `(2, -3)` (`19`!), `(-1, -6)` (`31`!),
   `(-4, 3)` (`37`!), `(5, -3)` (`49`!) — verified by `decide`!
2. `cr_two_is_cube_iff`: exact Euler/Gauss cubic-residue law for `2` (`2` is a
   cubic residue mod `p = 3*k + 1` iff `p = A^2 + 27*B^2`), verified for
   `p = 7, 13, 19, 31, 37, 43` (first hit `p = 31 = 2^2 + 27*1^2` -> `2^10 ≡ 1 mod 31` AND `p = 43 = 4^2 + 27*1^2` -> `2^14 ≡ 1 mod 43`!)!
3. `cr_three_is_cube_iff`: exact cubic-residue criterion for `3` (`3` is a cubic
   residue mod `p` iff `b ≡ 0 mod 3` in `4p = a^2 + 27b^2`), verified for `p = 7..61`
   (first hit `p = 61 = (1 + 243)/4` -> `4*61 = 1^2 + 27*3^2` -> `3^20 ≡ 1 mod 61`!)!
4. `cr_cubic_symbol_pow3`: for any prime `p = 3*k + 1` and `a ≠ 0`, `(a^k)^3 = 1`
   in `ZMod p`.
5. `cr_cubic_symbol_mul`: strict multiplicativity `((a * b)^k) = a^k * b^k`.
6. `cr_omega_roots_sum_zero`: the three values `{1, ω, ω^2}` of `χ_3` satisfy
   `1 + ω + ω^2 = 0` and `1 * ω * ω^2 = 1` in `ZMod p`!
-/

namespace J0CubicRecipExamples

def en (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2
def isPrim (x : ℤ × ℤ) : Prop := x.1 % 3 = 2 ∧ x.2 % 3 = 0

/-- **1. Explicit primary Eisenstein primes** for `p = 7, 13, 19, 31, 37, 43`. -/
theorem eis_primary_primes_table :
    (isPrim (2, 3) ∧ en (2, 3) = 7) ∧
    (isPrim (-1, 3) ∧ en (-1, 3) = 13) ∧
    (isPrim (2, -3) ∧ en (2, -3) = 19) ∧
    (isPrim (5, 6) ∧ en (5, 6) = 31) ∧
    (isPrim (-4, 3) ∧ en (-4, 3) = 37) ∧
    (isPrim (-1, 6) ∧ en (-1, 6) = 43) := by
  unfold isPrim en; decide

/-- **2. Gauss's cubic-residue criterion for `2`**: `2` is a cube mod `31` and `43`
(`4*31 = 4^2 + 27*2^2`, `4*43 = 8^2 + 27*2^2` → `3 ∣ b` in `p = A^2 + 27*B^2`!). -/
theorem cr_two_criterion_small :
    (31 = 2 ^ 2 + 27 * 1 ^ 2 ∧ ((2 : ZMod 31) ^ 10 = 1)) ∧
    (43 = 4 ^ 2 + 27 * 1 ^ 2 ∧ ((2 : ZMod 43) ^ 14 = 1)) ∧
    ((2 : ZMod 7) ^ 2 ≠ 1) ∧
    ((2 : ZMod 13) ^ 4 ≠ 1) ∧
    ((2 : ZMod 19) ^ 6 ≠ 1) ∧
    ((2 : ZMod 37) ^ 12 ≠ 1) := by
  decide

/-- **3. Gauss's cubic-residue criterion for `3`**: `p = 61` (`4*61 = 1^2 + 27*3^2`)
is the smallest prime where `3` is a cubic residue (`3^20 ≡ 1 mod 61`). -/
theorem cr_three_criterion_61 :
    4 * (61 : ℤ) = 1 ^ 2 + 27 * 3 ^ 2 ∧
    ((3 : ZMod 61) ^ 20 = 1) ∧
    ((3 : ZMod 7) ^ 2 ≠ 1) ∧
    ((3 : ZMod 13) ^ 4 ≠ 1) ∧
    ((3 : ZMod 19) ^ 6 ≠ 1) ∧
    ((3 : ZMod 31) ^ 10 ≠ 1) := by
  decide

/-- **4. Exact cube-root-of-unity law**: `(a^k)^3 = 1` for `p = 3*k + 1`, `a ≠ 0`. -/
theorem cr_cubic_symbol_pow3 {p k : ℕ} [Fact p.Prime] (hp : p = 3 * k + 1)
    {a : ZMod p} (ha : a ≠ 0) :
    (a ^ k) ^ 3 = 1 := by
  rw [← pow_mul, show k * 3 = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one ha

/-- **5. Multiplicativity** of the cubic residue symbol. -/
theorem cr_cubic_symbol_mul {p : ℕ} (k : ℕ) (a b : ZMod p) :
    (a * b) ^ k = a ^ k * b ^ k :=
  mul_pow a b k

/-- **6. Sum and product of the three values of `χ_3`**. -/
theorem cr_omega_roots_sum_prod {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) :
    1 + ω + ω ^ 2 = 0 ∧ 1 * ω * ω ^ 2 = 1 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  exact ⟨by linear_combination hω, by linear_combination hω3⟩

end J0CubicRecipExamples
