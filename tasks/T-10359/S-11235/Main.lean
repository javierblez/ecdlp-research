import Mathlib.Tactic

/-!
# `ECDLP.R1006.H1`: G_6-quotient doubling map and coprimality (T-10359)

Formal Lean 4 proof of the exact quotient numerator/denominator identities,
φ-invariance, and Bézout coprimality for the G_6 quotient doubling map
f_b(u) = N_b(u)/D_b(u) = u(u-8b)^3 / (64(u+b)^3) on j=0 curves E_b: y^2 = x^3 + b.

1. Numerator identity: (9*x^4 - 8*x*(x^3+b))^3 = x^3*(x^3-8b)^3 = N_b(b, x^3)
2. Denominator identity: (4*(x^3+b))^3 = 64*(x^3+b)^3 = D_b(b, x^3)
3. φ-invariance: N_b(b, (βx)^3) = N_b(b, x^3) when β^3 = 1
4. Bézout coprimality: (u+b) - u = b, (u+b) - (u-8b) = 9b
5. Quotient doubling: x([2]P)^3 = N_b(b, x^3) / D_b(b, x^3)
-/

namespace ECDLP.R1006

/-- Numerator polynomial of the G_6 quotient doubling map: N_b(b, u) = u * (u - 8b)^3. -/
def N_b {R : Type*} [CommRing R] (b u : R) : R :=
  u * (u - 8 * b) ^ 3

/-- Denominator polynomial of the G_6 quotient doubling map: D_b(b, u) = 64 * (u + b)^3. -/
def D_b {R : Type*} [CommRing R] (b u : R) : R :=
  64 * (u + b) ^ 3

/-- **1. Numerator identity**:
   (9*x^4 - 8*x*(x^3+b))^3 = x^3*(x^3-8b)^3 = N_b(b, x^3).

   Key algebraic step: 9*x^4 - 8*x*(x^3+b) = x^4 - 8*b*x = x*(x^3 - 8b). -/
theorem num_identity {R : Type*} [CommRing R] (b x : R) :
    (9 * x ^ 4 - 8 * x * (x ^ 3 + b)) ^ 3 = N_b b (x ^ 3) := by
  have h₁ : 9 * x ^ 4 - 8 * x * (x ^ 3 + b) = x * (x ^ 3 - 8 * b) := by
    ring
  rw [h₁]
  rw [N_b]
  ring

/-- **2. Denominator identity**:
   (4*(x^3+b))^3 = 64*(x^3+b)^3 = D_b(b, x^3). -/
theorem den_identity {R : Type*} [CommRing R] (b x : R) :
    (4 * (x ^ 3 + b)) ^ 3 = D_b b (x ^ 3) := by
  rw [D_b]
  ring

/-- **3. φ-invariance of numerator**:
   N_b(b, (βx)^3) = N_b(b, x^3) whenever β^3 = 1,
   since (βx)^3 = β^3 * x^3 = x^3. -/
theorem phi_invariance_num {R : Type*} [CommRing R] {b β x : R}
    (hβ : β ^ 3 = 1) :
    N_b b ((β * x) ^ 3) = N_b b (x ^ 3) := by
  have h₁ : (β * x) ^ 3 = x ^ 3 := by
    calc
      (β * x) ^ 3 = β ^ 3 * x ^ 3 := by ring
      _ = 1 * x ^ 3 := by rw [hβ]
      _ = x ^ 3 := by ring
  rw [h₁]
  <;> rw [N_b]

/-- **3. φ-invariance of denominator**:
   D_b(b, (βx)^3) = D_b(b, x^3) whenever β^3 = 1. -/
theorem phi_invariance_den {R : Type*} [CommRing R] {b β x : R}
    (hβ : β ^ 3 = 1) :
    D_b b ((β * x) ^ 3) = D_b b (x ^ 3) := by
  have h₁ : (β * x) ^ 3 = x ^ 3 := by
    calc
      (β * x) ^ 3 = β ^ 3 * x ^ 3 := by ring
      _ = 1 * x ^ 3 := by rw [hβ]
      _ = x ^ 3 := by ring
  rw [h₁]
  <;> rw [D_b]

/-- **4. Bézout coprimality identity 1**: (u + b) - u = b,
   showing gcd(u, u+b) divides b. -/
theorem bezout_coprimality_1 {R : Type*} [CommRing R] {u b : R} :
    (u + b) - u = b := by
  ring

/-- **4. Bézout coprimality identity 2**: (u + b) - (u - 8b) = 9b,
   showing gcd(u-8b, u+b) divides 9b.
   When char(F_p) > 3 and b ≠ 0, no degree cancellation occurs. -/
theorem bezout_coprimality_2 {R : Type*} [CommRing R] {u b : R} :
    (u + b) - (u - 8 * b) = 9 * b := by
  ring

/-- **5. Quotient doubling map**:
   x([2]P)^3 = N_b(b, x^3) / D_b(b, x^3),
   i.e. the doubling x-coordinate formula descends exactly to u = x^3. -/
theorem quotient_doubling {F : Type*} [Field F] (b x : F)
    (h : x ^ 3 + b ≠ 0) :
    ((x ^ 4 - 8 * b * x) / (4 * (x ^ 3 + b))) ^ 3 = N_b b (x ^ 3) / D_b b (x ^ 3) := by
  have h₁ : ((x ^ 4 - 8 * b * x) / (4 * (x ^ 3 + b))) ^ 3 =
      (x ^ 4 - 8 * b * x) ^ 3 / (4 * (x ^ 3 + b)) ^ 3 := by
    rw [div_pow]
  rw [h₁]
  have h₂ : (x ^ 4 - 8 * b * x) ^ 3 = x ^ 3 * (x ^ 3 - 8 * b) ^ 3 := by
    ring
  have h₃ : (4 * (x ^ 3 + b)) ^ 3 = 64 * (x ^ 3 + b) ^ 3 := by ring
  rw [h₂, h₃]
  rw [N_b, D_b]
  <;> field_simp [h]
  <;> ring
  <;> field_simp [h]
  <;> ring

end ECDLP.R1006
