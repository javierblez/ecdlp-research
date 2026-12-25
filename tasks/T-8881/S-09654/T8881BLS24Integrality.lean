import Mathlib.Tactic

/-!
# T-8881 (`ECDLP.R414J0.H2`): BLS24 integrality and r(u) ≡ 1 (mod 3)

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R414J0`.

Over `ℤ`, with `bls24_r u = u^8 - u^4 + 1` and
`bls24_p3 u = (u - 1)^2 * bls24_r u + 3*u` (representing `3*p(u)`):
- `3 | (u^8 - u^4)` and `bls24_r u % 3 = 1` for all `u`;
- `IsCoprime (bls24_r u) 3` and `Int.gcd (bls24_r u) 3 = 1`;
- for every `k`, `bls24_p3 (3*k+1) = 3 * bls24_p_of_k k` where
  `bls24_p_of_k k = 3*k^2*bls24_r (3*k+1) + (3*k+1)`;
- exact quotient `bls24_p3 (3*k+1)/3 = bls24_p_of_k k`;
- packaged target theorem `ECDLP.R414J0.H2`.
-/

namespace ECDLP.R414J0

/-- BLS24 subgroup-order polynomial `r(u) = u^8 - u^4 + 1`. -/
def bls24_r (u : ℤ) : ℤ :=
  u ^ 8 - u ^ 4 + 1

/-- Triple of BLS24 base-field polynomial: `3*p(u)`. -/
def bls24_p3 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * bls24_r u + 3 * u

/-- Exact integer quotient `p(3k+1) = 3*k^2*r(3k+1) + (3k+1)`. -/
def bls24_p_of_k (k : ℤ) : ℤ :=
  3 * k ^ 2 * bls24_r (3 * k + 1) + (3 * k + 1)

/-- For every integer `u`, `3` divides `u^8 - u^4`. -/
theorem three_dvd_u8_sub_u4 (u : ℤ) : (3 : ℤ) ∣ u ^ 8 - u ^ 4 := by
  have hmod : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · obtain ⟨q, rfl⟩ : ∃ q : ℤ, u = 3 * q := ⟨u / 3, by omega⟩
    refine ⟨q ^ 4 * (2187 * q ^ 4 - 27), ?_⟩
    ring
  · obtain ⟨q, rfl⟩ : ∃ q : ℤ, u = 3 * q + 1 := ⟨u / 3, by omega⟩
    refine ⟨2187 * q ^ 8 + 5832 * q ^ 7 + 6804 * q ^ 6 + 4536 * q ^ 5 +
        1863 * q ^ 4 + 468 * q ^ 3 + 66 * q ^ 2 + 4 * q, ?_⟩
    ring
  · obtain ⟨q, rfl⟩ : ∃ q : ℤ, u = 3 * q + 2 := ⟨u / 3, by omega⟩
    refine ⟨2187 * q ^ 8 + 11664 * q ^ 7 + 27216 * q ^ 6 + 36288 * q ^ 5 +
        30213 * q ^ 4 + 16056 * q ^ 3 + 5304 * q ^ 2 + 992 * q + 80, ?_⟩
    ring

/-- Unconditional congruence `bls24_r u % 3 = 1`. -/
theorem bls24_r_mod_three (u : ℤ) : bls24_r u % 3 = 1 := by
  obtain ⟨m, hm⟩ := three_dvd_u8_sub_u4 u
  unfold bls24_r
  omega

/-- Unconditional coprimality `IsCoprime (bls24_r u) 3`. -/
theorem bls24_r_isCoprime_three (u : ℤ) : IsCoprime (bls24_r u) 3 := by
  obtain ⟨m, hm⟩ := three_dvd_u8_sub_u4 u
  refine ⟨1, -m, ?_⟩
  unfold bls24_r
  linarith

/-- Unconditional `Int.gcd (bls24_r u) 3 = 1`. -/
theorem bls24_r_gcd_three (u : ℤ) : Int.gcd (bls24_r u) 3 = 1 := by
  have hcop : IsCoprime (bls24_r u) 3 := bls24_r_isCoprime_three u
  exact Int.isCoprime_iff_gcd_eq_one.mp hcop

/-- Exact factorization `bls24_p3 (3*k+1) = 3 * bls24_p_of_k k`. -/
theorem bls24_p3_eq_three_mul (k : ℤ) :
    bls24_p3 (3 * k + 1) = 3 * bls24_p_of_k k := by
  unfold bls24_p3 bls24_p_of_k bls24_r
  ring

/-- Exact quotient `bls24_p3 (3*k+1)/3 = bls24_p_of_k k`. -/
theorem bls24_p3_dvd_and_ediv (k : ℤ) :
    (3 : ℤ) ∣ bls24_p3 (3 * k + 1) ∧
      bls24_p3 (3 * k + 1) / 3 = bls24_p_of_k k := by
  rw [bls24_p3_eq_three_mul k]
  refine ⟨⟨bls24_p_of_k k, rfl⟩, ?_⟩
  omega

/-- For every `k`, `bls24_p_of_k k % 3 = 1`. -/
theorem bls24_p_mod_three (k : ℤ) : bls24_p_of_k k % 3 = 1 := by
  have hform : bls24_p_of_k k =
      3 * (k ^ 2 * bls24_r (3 * k + 1) + k) + 1 := by
    unfold bls24_p_of_k
    ring
  rw [hform]
  omega

/-- **T-8881 target theorem `ECDLP.R414J0.H2`**: packaged unconditional
`r(u) ≡ 1 mod 3`, coprimality, exact BLS24 integrality factorization and
quotient over `ℤ`. -/
theorem H2 (u k : ℤ) :
    bls24_r u % 3 = 1 ∧
      IsCoprime (bls24_r u) 3 ∧
      Int.gcd (bls24_r u) 3 = 1 ∧
      bls24_p3 (3 * k + 1) = 3 * bls24_p_of_k k ∧
      bls24_p3 (3 * k + 1) / 3 = bls24_p_of_k k :=
  ⟨bls24_r_mod_three u,
   bls24_r_isCoprime_three u,
   bls24_r_gcd_three u,
   bls24_p3_eq_three_mul k,
   (bls24_p3_dvd_and_ediv k).2⟩

end ECDLP.R414J0
