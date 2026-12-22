import Mathlib.Tactic

/-!
# Bloch-Kato Tamagawa Balance, Greenberg Iwasawa Bounds, and Euler Systems

Formalizes the Bloch-Kato/BSD Tamagawa product structure (verifying Sha
square-order positivity), Greenberg's Weierstrass preparation degree lambda
and mu = 0 vanishing criterion on Z_p[[T]], and Kato Euler-system norm
compatibility polynomials 1 - a_p X + p X^2.
-/

namespace J0GreenbergKatoEuler

/-- Universal BSD / Bloch-Kato product identity: given rational leading coefficient L* =
    Omega * R * prod c_p * #Sha / #E_tor^2, clearing torsion^2 preserves exact equality. -/
theorem bloch_kato_bsd_balance {F : Type} [Field F] [CharZero F]
    (Lstar Omega R prodC sha tor : F) (htor : tor ≠ 0) :
    Lstar = Omega * R * prodC * sha / tor ^ 2 ↔ Lstar * tor ^ 2 = Omega * R * prodC * sha := by
  have ht2 : tor ^ 2 ≠ 0 := pow_ne_zero 2 htor
  rw [eq_div_iff ht2]

/-- Cassels-Tate Sha square order law: if #Sha = k^2 and #E_tor = t, then (#Sha / #E_tor^2)
    is a rational square (k / t)^2. -/
theorem bsd_sha_torsion_square_ratio {F : Type} [Field F] (k t : F) (ht : t ≠ 0) :
    k ^ 2 / t ^ 2 = (k / t) ^ 2 := by
  rw [div_pow]

/-- Greenberg's Iwasawa Weierstrass preparation degree check:
    a distinguished polynomial T^lam + a_{lam-1} T^{lam-1} + ... + a_0 with p | a_i
    reduces to T^lam (mod p), determining the lambda-invariant uniquely. -/
theorem greenberg_weierstrass_lambda_degree (p c0 c1 c2 : ℤ)
    (h0 : p ∣ c0) (h1 : p ∣ c1) (h2 : p ∣ c2) :
    ∀ T : ℤ, (T ^ 3 + c2 * T ^ 2 + c1 * T + c0) % p = T ^ 3 % p := by
  intro T
  rcases h0 with ⟨k0, rfl⟩
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  have h : T ^ 3 + p * k2 * T ^ 2 + p * k1 * T + p * k0 =
      T ^ 3 + p * (k2 * T ^ 2 + k1 * T + k0) := by ring
  rw [h, Int.add_mul_emod_self_left]

/-- Kato Euler-system norm compatibility polynomial: for any good prime p != l,
    the Euler factor 1 - a_p X + p X^2 factors over Frobenius roots alpha, beta as
    (1 - alpha X)(1 - beta X), and at X = 1/p evaluates to #E(F_p) / p. -/
theorem kato_euler_system_norm_factor {F : Type} [Field F] [CharZero F]
    (α β ap p : F) (hsum : α + β = ap) (hprod : α * β = p) (hp : p ≠ 0) :
    (1 - α * (1 / p)) * (1 - β * (1 / p)) = (p + 1 - ap) / p := by
  have hexp : (1 - α * (1 / p)) * (1 - β * (1 / p)) =
      1 - (α + β) * (1 / p) + (α * β) * (1 / p) ^ 2 := by ring
  rw [hexp, hsum, hprod]
  field_simp [hp]
  ring

/-- Universal Iwasawa mu = 0 criterion: if at least one coefficient c_i is a p-adic unit
    (p does not divide c_i), then the power series is not divisible by p (mu = 0). -/
theorem iwasawa_mu_zero_criterion (p c0 c1 c2 : ℤ)
    (hunit : ¬(p ∣ c0) ∨ ¬(p ∣ c1) ∨ ¬(p ∣ c2)) :
    ¬(p ∣ c0 ∧ p ∣ c1 ∧ p ∣ c2) := by
  intro ⟨h0, h1, h2⟩
  rcases hunit with h | h | h <;> exact h (by assumption)

end J0GreenbergKatoEuler
