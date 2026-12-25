import Mathlib.Tactic

/-!
# T-8794 (`ECDLP.R413J0.H2`): Unconditional `r(u) ≡ 1 (mod 3)` and BLS12 `p(u) ∈ ℤ` Integrality

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.R413J0`.

Proves unconditionally over `ℤ`:
1. `bls12_r u = u ^ 4 - u ^ 2 + 1` satisfies `bls12_r u % 3 = 1` for every `u : ℤ`.
2. `IsCoprime (bls12_r u) 3` and `Int.gcd (bls12_r u) 3 = 1` for every `u : ℤ`,
   guaranteeing the factor `3` in HHT final exponentiation never cancels `r(u)`.
3. For every `k : ℤ` and `u = 3 * k + 1`, `bls12_p3 (3 * k + 1) = 3 * bls12_p_of_k k`
   where `bls12_p_of_k k = 3 * k ^ 2 * bls12_r (3 * k + 1) + (3 * k + 1)`, hence
   `3 ∣ bls12_p3 (3 * k + 1)` with exact quotient `bls12_p_of_k k`.
4. Exact integrality characterization: `3 ∣ bls12_p3 u ↔ u % 3 = 1`.
5. Residue classes: `bls12_p_of_k k % 3 = 1` and `bls12_r u % 9 ∈ {1, 4, 7}`.
6. Packaged main theorem `ECDLP.R413J0.H2`.
-/

namespace ECDLP.R413J0

/-- BLS12 subgroup-order polynomial `r(u) = u^4 - u^2 + 1` over `ℤ`. -/
def bls12_r (u : ℤ) : ℤ :=
  u ^ 4 - u ^ 2 + 1

/-- Triple of the BLS12 base-field polynomial `3 * p(u) = (u - 1)^2 * r(u) + 3 * u`. -/
def bls12_p3 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * bls12_r u + 3 * u

/-- Exact integer quotient `p(3*k + 1) = 3 * k^2 * r(3*k + 1) + (3*k + 1)`. -/
def bls12_p_of_k (k : ℤ) : ℤ :=
  3 * k ^ 2 * bls12_r (3 * k + 1) + (3 * k + 1)

/-- For every integer `u`, `3` divides `u^4 - u^2`. -/
theorem three_dvd_u4_sub_u2 (u : ℤ) : (3 : ℤ) ∣ u ^ 4 - u ^ 2 := by
  have hmod : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · obtain ⟨q, rfl⟩ : ∃ q : ℤ, u = 3 * q := ⟨u / 3, by omega⟩
    refine ⟨27 * q ^ 4 - 3 * q ^ 2, ?_⟩
    ring
  · obtain ⟨q, rfl⟩ : ∃ q : ℤ, u = 3 * q + 1 := ⟨u / 3, by omega⟩
    refine ⟨27 * q ^ 4 + 36 * q ^ 3 + 15 * q ^ 2 + 2 * q, ?_⟩
    ring
  · obtain ⟨q, rfl⟩ : ∃ q : ℤ, u = 3 * q + 2 := ⟨u / 3, by omega⟩
    refine ⟨27 * q ^ 4 + 72 * q ^ 3 + 69 * q ^ 2 + 28 * q + 4, ?_⟩
    ring

/-- Unconditional congruence `r(u) % 3 = 1` for every `u : ℤ`. -/
theorem bls12_r_mod_three (u : ℤ) : bls12_r u % 3 = 1 := by
  obtain ⟨m, hm⟩ := three_dvd_u4_sub_u2 u
  unfold bls12_r
  omega

/-- Unconditional coprimality `IsCoprime (bls12_r u) 3` for every `u : ℤ`. -/
theorem bls12_r_isCoprime_three (u : ℤ) : IsCoprime (bls12_r u) 3 := by
  obtain ⟨m, hm⟩ := three_dvd_u4_sub_u2 u
  refine ⟨1, -m, ?_⟩
  unfold bls12_r
  linarith

/-- Unconditional integer `gcd(r(u), 3) = 1` for every `u : ℤ`. -/
theorem bls12_r_gcd_three (u : ℤ) : Int.gcd (bls12_r u) 3 = 1 := by
  have hcop : IsCoprime (bls12_r u) 3 := bls12_r_isCoprime_three u
  exact Int.isCoprime_iff_gcd_eq_one.mp hcop

/-- Exact integer factorization `bls12_p3 (3*k + 1) = 3 * bls12_p_of_k k`. -/
theorem bls12_p3_eq_three_mul (k : ℤ) :
    bls12_p3 (3 * k + 1) = 3 * bls12_p_of_k k := by
  unfold bls12_p3 bls12_p_of_k bls12_r
  ring

/-- Divisibility `3 ∣ bls12_p3 (3*k + 1)` and exact division quotient. -/
theorem bls12_p3_dvd_and_ediv (k : ℤ) :
    (3 : ℤ) ∣ bls12_p3 (3 * k + 1) ∧ bls12_p3 (3 * k + 1) / 3 = bls12_p_of_k k := by
  rw [bls12_p3_eq_three_mul k]
  refine ⟨⟨bls12_p_of_k k, rfl⟩, ?_⟩
  omega

/-- Exact integrality equivalence: `3 ∣ bls12_p3 u ↔ u % 3 = 1`. -/
theorem bls12_p3_dvd_iff (u : ℤ) : (3 : ℤ) ∣ bls12_p3 u ↔ u % 3 = 1 := by
  constructor
  · intro hdvd
    have hmod : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, u = 3 * q := ⟨u / 3, by omega⟩
      obtain ⟨t, ht⟩ := three_dvd_u4_sub_u2 (3 * q)
      rcases hdvd with ⟨m, hm⟩
      unfold bls12_p3 bls12_r at hm
      have hform :
          (3 * q - 1) ^ 2 * ((3 * q) ^ 4 - (3 * q) ^ 2 + 1) + 3 * (3 * q) =
            3 * ((3 * q - 1) ^ 2 * t + 3 * q ^ 2 + q) + 1 := by
        linear_combination (3 * q - 1) ^ 2 * ht
      omega
    · exact h1
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, u = 3 * q + 2 := ⟨u / 3, by omega⟩
      obtain ⟨t, ht⟩ := three_dvd_u4_sub_u2 (3 * q + 2)
      rcases hdvd with ⟨m, hm⟩
      unfold bls12_p3 bls12_r at hm
      have hform :
          (3 * q + 2 - 1) ^ 2 * ((3 * q + 2) ^ 4 - (3 * q + 2) ^ 2 + 1) + 3 * (3 * q + 2) =
            3 * ((3 * q + 1) ^ 2 * t + 3 * q ^ 2 + 5 * q + 2) + 1 := by
        linear_combination (3 * q + 1) ^ 2 * ht
      omega
  · intro h1
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, u = 3 * k + 1 := ⟨u / 3, by omega⟩
    exact (bls12_p3_dvd_and_ediv k).1

/-- For every `k : ℤ`, `bls12_p_of_k k ≡ 1 (mod 3)` (hence `p(3*k + 1) % 3 = 1`). -/
theorem bls12_p_mod_three (k : ℤ) : bls12_p_of_k k % 3 = 1 := by
  have hform : bls12_p_of_k k = 3 * (k ^ 2 * bls12_r (3 * k + 1) + k) + 1 := by
    unfold bls12_p_of_k
    ring
  rw [hform]
  omega

/-- Residue classification modulo `9`: `bls12_r u % 9` lies in `{1, 4, 7}` for every `u : ℤ`. -/
theorem bls12_r_mod_nine (u : ℤ) :
    bls12_r u % 9 = 1 ∨ bls12_r u % 9 = 4 ∨ bls12_r u % 9 = 7 := by
  have h := bls12_r_mod_three u
  omega

/-- **Main target theorem `ECDLP.R413J0.H2`**:
Unconditionally over `ℤ`, for all `u, k : ℤ`:
1. `r(u) % 3 = 1`, `IsCoprime (r u) 3`, and `Int.gcd (r u) 3 = 1`;
2. `3 ∣ bls12_p3 (3 * k + 1)` with exact quotient `bls12_p_of_k k = 3 * k^2 * r(3*k+1) + (3*k+1)`;
3. `3 ∣ bls12_p3 u ↔ u % 3 = 1`. -/
theorem H2 (u k : ℤ) :
    bls12_r u % 3 = 1 ∧
      IsCoprime (bls12_r u) 3 ∧
      Int.gcd (bls12_r u) 3 = 1 ∧
      bls12_p3 (3 * k + 1) = 3 * bls12_p_of_k k ∧
      bls12_p3 (3 * k + 1) / 3 = bls12_p_of_k k ∧
      ((3 : ℤ) ∣ bls12_p3 u ↔ u % 3 = 1) :=
  ⟨bls12_r_mod_three u,
   bls12_r_isCoprime_three u,
   bls12_r_gcd_three u,
   bls12_p3_eq_three_mul k,
   (bls12_p3_dvd_and_ediv k).2,
   bls12_p3_dvd_iff u⟩

end ECDLP.R413J0
