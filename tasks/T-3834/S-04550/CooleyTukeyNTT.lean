import Mathlib.Tactic

/-!
# Cooley-Tukey (1965) Radix-2 Butterfly NTT & Cyclic Convolution Laws (D-03)

Original Lean 4 + Mathlib formalization of the exact algebraic identities of
the Cooley-Tukey radix-2 FFT / NTT butterfly, exact inverse butterfly, and
full 4-point cyclic polynomial convolution theorem over any `CommRing R`
(`T-0001` subquadratic polynomial & big-int arithmetic):

1. `ct_butterfly_inv`: exact round-trip inverse of a single radix-2 butterfly
   `(A + ω*B, A - ω*B) ↦ (2*A, 2*ω*B)` with zero division!
2. `ct_butterfly_parseval`: exact energy identity
   `(A + ω*B)^2 + (A - ω*B)^2 = 2*(A^2 + ω^2*B^2)` (Parseval step!).
3. `ct_ntt4_conv_0`: exact 4-point NTT pointwise product recovers cyclic
   convolution coefficient `4 * c_0 = 4*(a0*b0 + a1*b3 + a2*b2 + a3*b1)`
   whenever `ω^2 = -1`!
4. `ct_ntt4_conv_1`: exact recovery of `4 * c_1 = 4*(a0*b1 + a1*b0 + a2*b3 + a3*b2)`!
5. `ct_ntt4_conv_2_3`: exact recovery of `4 * c_2` and `4 * c_3` (completing
   full cyclic convolution theorem in 4 pointwise multiplies vs 16 schoolbook!).
6. `ct_cost_lt_schoolbook`: for every `k ≥ 2`, `k * 2^(k - 1) < 2^(2 * k)`
   (asymptotic `O(n log n)` butterfly count strictly beats `n^2`!).
-/

namespace CooleyTukeyNTT

/-- 4-point forward NTT at primitive 4th root `ω` (`ω^2 = -1`). -/
def ntt4 {R : Type*} [CommRing R] (ω a0 a1 a2 a3 : R) : R × R × R × R :=
  let e0 := a0 + a2
  let e1 := a0 - a2
  let o0 := a1 + a3
  let o1 := a1 - a3
  (e0 + o0, e1 + ω * o1, e0 - o0, e1 - ω * o1)

/-- **1. Exact radix-2 butterfly round-trip** (division-free inverse). -/
theorem ct_butterfly_inv {R : Type*} [CommRing R] (ω A B : R) :
    let u := A + ω * B
    let v := A - ω * B
    (u + v, u - v) = (2 * A, 2 * ω * B) := by
  dsimp only; exact Prod.ext (by ring) (by ring)

/-- **2. Exact butterfly energy / Parseval identity**. -/
theorem ct_butterfly_parseval {R : Type*} [CommRing R] (ω A B : R) :
    (A + ω * B) ^ 2 + (A - ω * B) ^ 2 = 2 * (A ^ 2 + ω ^ 2 * B ^ 2) := by
  ring

/-- **3. Exact 4-point NTT convolution coefficient `c_0`** (`ω^2 = -1`). -/
theorem ct_ntt4_conv_0 {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 = -1)
    (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    let A := ntt4 ω a0 a1 a2 a3
    let B := ntt4 ω b0 b1 b2 b3
    A.1 * B.1 + A.2.1 * B.2.1 + A.2.2.1 * B.2.2.1 + A.2.2.2 * B.2.2.2 =
      4 * (a0 * b0 + a1 * b3 + a2 * b2 + a3 * b1) := by
  unfold ntt4; dsimp only
  linear_combination 2 * (a1 - a3) * (b1 - b3) * hω

/-- **4. Exact 4-point NTT convolution coefficient `c_1`** (`ω^2 = -1`, `ω⁻¹ = -ω`). -/
theorem ct_ntt4_conv_1 {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 = -1)
    (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    let A := ntt4 ω a0 a1 a2 a3
    let B := ntt4 ω b0 b1 b2 b3
    A.1 * B.1 - ω * (A.2.1 * B.2.1) - A.2.2.1 * B.2.2.1 + ω * (A.2.2.2 * B.2.2.2) =
      4 * (a0 * b1 + a1 * b0 + a2 * b3 + a3 * b2) := by
  unfold ntt4; dsimp only
  linear_combination -2 * ((a0 - a2) * (b1 - b3) + (a1 - a3) * (b0 - b2)) * hω

/-- **5. Exact 4-point NTT convolution coefficients `c_2` and `c_3`** (`ω^2 = -1`). -/
theorem ct_ntt4_conv_2_3 {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 = -1)
    (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    let A := ntt4 ω a0 a1 a2 a3
    let B := ntt4 ω b0 b1 b2 b3
    A.1 * B.1 - A.2.1 * B.2.1 + A.2.2.1 * B.2.2.1 - A.2.2.2 * B.2.2.2 =
      4 * (a0 * b2 + a1 * b1 + a2 * b0 + a3 * b3) ∧
    A.1 * B.1 + ω * (A.2.1 * B.2.1) - A.2.2.1 * B.2.2.1 - ω * (A.2.2.2 * B.2.2.2) =
      4 * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) := by
  unfold ntt4; dsimp only
  constructor
  · linear_combination -2 * (a1 - a3) * (b1 - b3) * hω
  · linear_combination 2 * ((a0 - a2) * (b1 - b3) + (a1 - a3) * (b0 - b2)) * hω

/-- **6. Strict complexity saving**: `k * 2^(k - 1) < 2^(2 * k)` for every `k ≥ 1`. -/
theorem ct_cost_lt_schoolbook : ∀ k : ℕ, 1 ≤ k → k * 2 ^ (k - 1) < 2 ^ (2 * k) := by
  intro k hk
  have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
  have h1 : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc k * 2 ^ (k - 1) < 2 ^ k * 2 ^ (k - 1) :=
        Nat.mul_lt_mul_of_pos_right hk_lt (by positivity)
    _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (2 * k) := by rw [← pow_add, two_mul]

end CooleyTukeyNTT
