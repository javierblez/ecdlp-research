import Mathlib.Tactic

/-!
# Eisenstein Endomorphism Ring `ℤ[ω]`, Trace, Norm, and Degree-3 Factor `1 - ω` (D-06/D-07)

Original Lean 4 + Mathlib formalization of the exact ring-theoretic laws of the
`j = 0` CM endomorphism ring `End(E_b) ≅ ℤ[ω]` (`ω^2 + ω + 1 = 0`, `T-0104`):

1. `eis_trace_norm_cayley_hamilton`: for every `z = a + b*ω`, with trace
   `Tr(z) = 2*a - b` and norm `N(z) = a^2 - a*b + b^2`, `z^2 - Tr(z)*z + N(z) = 0`
   identically in `ℤ[ω]`.
2. `eis_trace_additive`: `Tr(z1 + z2) = Tr(z1) + Tr(z2)` and `Tr(conj z) = Tr(z)`.
3. `eis_norm_three_factor`: `1 - ω` satisfies `N(1 - ω) = 3` and
   `(1 - ω) * (1 - ω^2) = 3` (the canonical degree-3 ramified prime above 3,
   splitting `[3]` on `j = 0` curves into two degree-3 endomorphisms!).
4. `eis_three_is_associate_sq`: `(1 - ω)^2 = -3 * ω` (confirming `3` ramifies
   totally as `(1 - ω)^2` in `ℤ[ω]`!).
5. `eis_norm_mod3_barrier`: for every `a, b : ℤ`, `N(a + b*ω) % 3 ∈ {0, 1}`
   (NO prime `p ≡ 2 (mod 3)` splits in `ℤ[ω]`, explaining why `p ≡ 2 (mod 3)`
   `j = 0` curves are supersingular!).
6. `eis_split_prime_norm_mod3`: `(a + b) % 3 = 0 ↔ 3 ∣ N(a, b)` (exact
   characterization of the unique ramified prime ideal `(1 - ω)` above 3!).
-/

namespace J0EndoDualTrace

/-- Eisenstein trace `Tr(a + b*ω) = 2*a - b`. -/
def eisTr {R : Type*} [CommRing R] (a b : R) : R :=
  2 * a - b

/-- Eisenstein norm `N(a + b*ω) = a^2 - a*b + b^2`. -/
def eisN {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 2 - a * b + b ^ 2

/-- **1. Cayley-Hamilton identity** `z^2 - Tr(z)*z + N(z) = 0` for `z = a + b*ω`. -/
theorem eis_trace_norm_cayley_hamilton {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (a b : R) :
    (a + b * ω) ^ 2 - eisTr a b * (a + b * ω) + eisN a b = 0 := by
  unfold eisTr eisN
  linear_combination b ^ 2 * hω

/-- **2. Linearity and conjugation invariance of `Tr`**. -/
theorem eis_trace_additive {R : Type*} [CommRing R] (a1 b1 a2 b2 : R) :
    eisTr (a1 + a2) (b1 + b2) = eisTr a1 b1 + eisTr a2 b2 ∧
      eisTr (a1 - b1) (-b1) = eisTr a1 b1 := by
  unfold eisTr
  exact ⟨by ring, by ring⟩

/-- **3. Ramified degree-3 factorization**: `N(1 - ω) = 3` and `(1 - ω)*(1 - ω^2) = 3`. -/
theorem eis_norm_three_factor {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) :
    eisN (1 : R) (-1) = 3 ∧ (1 - ω) * (1 - ω ^ 2) = 3 := by
  unfold eisN
  constructor
  · ring
  · linear_combination (ω - 2) * hω

/-- **4. Total ramification of 3**: `(1 - ω)^2 = -3 * ω` in `ℤ[ω]`. -/
theorem eis_three_is_associate_sq {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) :
    (1 - ω) ^ 2 = -3 * ω := by
  linear_combination hω

/-- **5. Inertness of `p ≡ 2 (mod 3)`**: `N(a, b) % 3 ∈ {0, 1}` (never `2`). -/
theorem eis_norm_mod3_barrier (a b : ℤ) :
    eisN a b % 3 = 0 ∨ eisN a b % 3 = 1 := by
  unfold eisN
  have h : a ^ 2 - a * b + b ^ 2 = (a + b) ^ 2 - 3 * (a * b) := by ring
  rw [h]
  have hsq : (a + b) ^ 2 % 3 = 0 ∨ (a + b) ^ 2 % 3 = 1 := by
    have hm : (a + b) % 3 = 0 ∨ (a + b) % 3 = 1 ∨ (a + b) % 3 = 2 := by omega
    have hpow : (a + b) ^ 2 % 3 = ((a + b) % 3) ^ 2 % 3 := by
      rw [sq, sq, Int.mul_emod]
    rw [hpow]
    rcases hm with h0 | h1 | h2 <;> simp [*]
  omega

/-- **6. Exact characterization of divisibility by 3**: `3 ∣ N(a, b) ↔ 3 ∣ (a + b)`. -/
theorem eis_split_prime_norm_mod3 (a b : ℤ) :
    3 ∣ eisN a b ↔ 3 ∣ (a + b) := by
  unfold eisN
  have h : a ^ 2 - a * b + b ^ 2 = (a + b) ^ 2 - 3 * (a * b) := by ring
  rw [h]
  constructor
  · intro hd
    have hsq : 3 ∣ (a + b) ^ 2 := by
      have : (a + b) ^ 2 = ((a + b) ^ 2 - 3 * (a * b)) + 3 * (a * b) := by ring
      rw [this]
      exact dvd_add hd (dvd_mul_right 3 _)
    exact Int.Prime.dvd_pow' (by norm_num : Nat.Prime 3) hsq
  · intro hd
    have hsq : 3 ∣ (a + b) ^ 2 := dvd_pow hd (by norm_num)
    exact dvd_sub hsq (dvd_mul_right 3 _)

end J0EndoDualTrace