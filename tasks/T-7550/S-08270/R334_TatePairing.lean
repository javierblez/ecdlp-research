import Mathlib.Tactic

namespace ECDLP.R334Tate

/-- Reduced Tate pairing final exponentiation lands in `μ_r`: if
`x^(p^2-1) = 1` and `p^2-1 = r*e`, then `(x^e)^r = 1`. -/
theorem tate_final_exp_mu_r {M : Type*} [CommMonoid M]
    (x : M) (p r e : ℕ) (hE : p * p - 1 = r * e)
    (hx : x ^ (p * p - 1) = 1) :
    (x ^ e) ^ r = 1 := by
  rw [← pow_mul, mul_comm, ← hE, hx]

/-- Pairing bilinearity exponent law: `(g^a)^b = g^(a*b)`. -/
theorem tate_pairing_bilinear {M : Type*} [CommMonoid M]
    (g : M) (a b : ℕ) :
    (g ^ a) ^ b = g ^ (a * b) := by
  rw [pow_mul]

/-- Non-degenerate pairing extraction uniqueness: if `g` has exact order
`r` and `h = g^k`, then any exponent `k'` with `g^k' = h` satisfies
`k' ≡ k (mod r)`. -/
theorem tate_nondeg_extract {Gp : Type*} [Group Gp]
    (g h : Gp) (r k : ℕ) (hord : orderOf g = r)
    (hh : h = g ^ k) :
    ∀ k' : ℕ, g ^ k' = h → k' % r = k % r := by
  intro k' hk'
  rw [hh] at hk'
  have hmod : k' ≡ k [MOD orderOf g] :=
    (pow_eq_pow_iff_modEq (x := g) (m := k) (n := k')).mp hk'
  rw [hord] at hmod
  simpa [Nat.ModEq] using hmod

/-- Kernel-checked concrete parameters for the inline 24-bit supersingular
curve `E: y^2 = x^3 + x`: p is 24-bit, p=3 mod 4, p+1 = 12*r, and r=699077
is 20-bit. -/
theorem tate_concrete_params :
    (2 ^ 23 < 8388923 ∧ 8388923 < 2 ^ 24) ∧
    (8388923 % 4 = 3) ∧
    (8388923 + 1 = 12 * 699077) ∧
    (2 ^ 19 < 699077 ∧ 699077 < 2 ^ 20) := by
  norm_num

/-- Packaged Tate pairing support facts. -/
theorem main {M : Type*} [CommMonoid M] (x g : M) (p r e a b : ℕ)
    (hE : p * p - 1 = r * e) (hx : x ^ (p * p - 1) = 1) :
    ((x ^ e) ^ r = 1) ∧
    ((g ^ a) ^ b = g ^ (a * b)) ∧
    ((2 ^ 23 < 8388923 ∧ 8388923 < 2 ^ 24) ∧
      8388923 + 1 = 12 * 699077) := by
  exact ⟨tate_final_exp_mu_r x p r e hE hx,
    tate_pairing_bilinear g a b,
    ⟨tate_concrete_params.1, tate_concrete_params.2.2.1⟩⟩

end ECDLP.R334Tate
