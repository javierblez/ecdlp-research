import Mathlib

/-!
# J0-BLS12-Ate.3: BLS12-381 vs. BLS12-377 Optimal Ate Sparsity, `2`-Adicity & Embedding Degree `k = 12`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) proving:

1. `bls12_r_minus_one_factor`: universal factorization
   `r(z) - 1 = z ^ 2 * (z - 1) * (z + 1)` governing FFT `2`-adicity `v₂(r - 1)`.
2. `phi12_dvd_p12_sub_one`: universal cyclotomic factorization
   `(p ^ 4 - p ^ 2 + 1) * (p ^ 8 + p ^ 6 - p ^ 2 - 1) = p ^ 12 - 1`.
3. `bls12_381_ate_sparsity_and_k12`: exact certification for BLS12-381
   (`z = -0xd201000000010000`): binary length `64`, Hamming weight `6`
   (`63` Miller-loop doublings + `5` additions), exact `v₂(r - 1) = 32`,
   exact `v₂(p - 1) = 1`, `4p = t^2 + 3v^2`, and exact embedding degree `k = 12`.
4. `bls12_377_ate_sparsity_and_k12`: exact certification for BLS12-377
   (`z = 0x8508c00000000001`): binary length `64`, Hamming weight `7`
   (`63` Miller-loop doublings + `6` additions), exact `v₂(r - 1) = 47`,
   exact `v₂(p - 1) = 46`, `4p = t^2 + 3v^2`, and exact embedding degree `k = 12`.
5. `bls12_377_vs_381_fft_gain`: exact comparison confirming BLS12-377 gains
   `47 - 32 = 15` bits of scalar-field `2`-adicity (`2^15 = 32768x` larger FFT
   domain) at a cost of only `+1` Optimal Ate Miller-loop addition (`7 - 6 = 1`).
-/

namespace Bls12AteSparsity

/-- Structural binary Hamming weight of the low `k` bits of `n` (kernel-reducible). -/
def bitWeight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + bitWeight k (n / 2)

/-- **Universal BLS12 `r(z) - 1` factorization**:
`z^4 - z^2 = z^2 * (z - 1) * (z + 1)`, explaining why even `z` yields
`v₂(r - 1) = 2 * v₂(z)` (BLS12-381: `2 * 16 = 32`) while odd `z` yields
`v₂(r - 1) = v₂(z - 1) + v₂(z + 1)` (BLS12-377: `46 + 1 = 47`). -/
theorem bls12_r_minus_one_factor {R : Type*} [CommRing R] (z : R) :
    (z ^ 4 - z ^ 2 + 1) - 1 = z ^ 2 * (z - 1) * (z + 1) := by
  ring

/-- **Cyclotomic `Φ₁₂(p)` divides `p^12 - 1`**: universal polynomial identity. -/
theorem phi12_dvd_p12_sub_one {R : Type*} [CommRing R] (p : R) :
    (p ^ 4 - p ^ 2 + 1) * (p ^ 8 + p ^ 6 - p ^ 2 - 1) = p ^ 12 - 1 := by
  ring

def z381 : ℤ := -0xd201000000010000
def az381 : ℕ := 0xd201000000010000
def z377 : ℤ := 0x8508c00000000001
def az377 : ℕ := 0x8508c00000000001

/-- Concrete certification for **BLS12-381** (`z = -0xd201000000010000`):
exact binary length `64`, Hamming weight `6` (`63` doublings, `5` additions),
exact `v₂(r - 1) = 32`, `v₂(p - 1) = 1`, `4p = t^2 + 3v^2`, and exact `k = 12`. -/
theorem bls12_381_ate_sparsity_and_k12 :
    let r : ℤ := z381 ^ 4 - z381 ^ 2 + 1
    let t : ℤ := z381 + 1
    let h₁ : ℤ := (z381 - 1) ^ 2 / 3
    let p : ℤ := h₁ * r + z381
    let v : ℤ := (z381 - 1) * (2 * z381 ^ 2 - 1) / 3
    let p1 : ℤ := p % r
    let p2 : ℤ := (p1 * p1) % r
    let p3 : ℤ := (p2 * p1) % r
    let p4 : ℤ := (p2 * p2) % r
    let p6 : ℤ := (p4 * p2) % r
    let p12 : ℤ := (p6 * p6) % r
    2 ^ 63 ≤ az381 ∧ az381 < 2 ^ 64 ∧
    bitWeight 64 az381 = 6 ∧
    (r - 1) % (2 ^ 32) = 0 ∧ (r - 1) % (2 ^ 33) ≠ 0 ∧
    (p - 1) % 2 = 0 ∧ (p - 1) % 4 ≠ 0 ∧
    4 * p = t ^ 2 + 3 * v ^ 2 ∧
    (p4 - p2 + 1) % r = 0 ∧
    p12 = 1 ∧ p1 ≠ 1 ∧ p2 ≠ 1 ∧ p3 ≠ 1 ∧ p4 ≠ 1 ∧ p6 ≠ 1 := by
  decide

/-- Concrete certification for **BLS12-377** (`z = 0x8508c00000000001`):
exact binary length `64`, Hamming weight `7` (`63` doublings, `6` additions),
exact `v₂(r - 1) = 47`, `v₂(p - 1) = 46`, `4p = t^2 + 3v^2`, and exact `k = 12`. -/
theorem bls12_377_ate_sparsity_and_k12 :
    let r : ℤ := z377 ^ 4 - z377 ^ 2 + 1
    let t : ℤ := z377 + 1
    let h₁ : ℤ := (z377 - 1) ^ 2 / 3
    let p : ℤ := h₁ * r + z377
    let v : ℤ := (z377 - 1) * (2 * z377 ^ 2 - 1) / 3
    let p1 : ℤ := p % r
    let p2 : ℤ := (p1 * p1) % r
    let p3 : ℤ := (p2 * p1) % r
    let p4 : ℤ := (p2 * p2) % r
    let p6 : ℤ := (p4 * p2) % r
    let p12 : ℤ := (p6 * p6) % r
    2 ^ 63 ≤ az377 ∧ az377 < 2 ^ 64 ∧
    bitWeight 64 az377 = 7 ∧
    (r - 1) % (2 ^ 47) = 0 ∧ (r - 1) % (2 ^ 48) ≠ 0 ∧
    (p - 1) % (2 ^ 46) = 0 ∧ (p - 1) % (2 ^ 47) ≠ 0 ∧
    4 * p = t ^ 2 + 3 * v ^ 2 ∧
    (p4 - p2 + 1) % r = 0 ∧
    p12 = 1 ∧ p1 ≠ 1 ∧ p2 ≠ 1 ∧ p3 ≠ 1 ∧ p4 ≠ 1 ∧ p6 ≠ 1 := by
  decide

/-- Exact sparsity vs. FFT `2`-adicity trade-off between BLS12-377 and BLS12-381. -/
theorem bls12_377_vs_381_fft_gain :
    bitWeight 64 az377 - bitWeight 64 az381 = 1 ∧
    64 - 1 = 63 ∧
    47 - 32 = 15 ∧
    2 ^ 15 = 32768 := by
  decide

end Bls12AteSparsity
