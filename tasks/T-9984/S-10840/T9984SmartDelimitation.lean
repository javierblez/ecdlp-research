import Mathlib.Tactic

namespace ECDLP.R994.Delimitation

/-- Theorem 1: Exact arithmetic characterization of the anomalous j = 0 locus:
`4 * p - 1 = 3 * v^2` over `ℕ` (for `p ≥ 1`) holds if and only if
`v = 2 * a - 1` and `p = 3 * a^2 - 3 * a + 1` for some `a ≥ 1`. -/
theorem anomalous_j0_iff (p v : ℕ) (hp : 1 ≤ p) :
    4 * p - 1 = 3 * v ^ 2 ↔
      ∃ a : ℕ, 1 ≤ a ∧ v = 2 * a - 1 ∧ p = 3 * a ^ 2 - 3 * a + 1 := by
  constructor
  · intro h
    have hv_odd : v % 2 = 1 := by
      have h4 : (4 * p - 1) % 2 = 1 := by omega
      have h3 : (3 * v ^ 2) % 2 = (v % 2) * (v % 2) % 2 := by
        simp [sq, Nat.mul_mod]
      have hmod : (3 * v ^ 2) % 2 = 1 := by omega
      rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1
      · simp [hv0] at h3; omega
      · exact hv1
    refine ⟨v / 2 + 1, by omega, by omega, ?_⟩
    have hv : v = 2 * (v / 2) + 1 := by omega
    have h4p : 4 * p = 3 * v ^ 2 + 1 := by omega
    set m : ℕ := v / 2
    have h1 : 4 * p = 4 * (3 * m ^ 2 + 3 * m + 1) := by
      calc
        4 * p = 3 * v ^ 2 + 1 := h4p
        _ = 3 * (2 * m + 1) ^ 2 + 1 := by rw [hv]
        _ = 4 * (3 * m ^ 2 + 3 * m + 1) := by ring
    have hp_eq : p = 3 * m ^ 2 + 3 * m + 1 := by omega
    have hsub : 3 * (m + 1) ^ 2 - 3 * (m + 1) + 1 = 3 * m ^ 2 + 3 * m + 1 := by
      have hle : 3 * (m + 1) ≤ 3 * (m + 1) ^ 2 := by nlinarith
      zify [hle]
      ring
    omega
  · rintro ⟨a, ha, rfl, rfl⟩
    have h1 : 1 ≤ 2 * a := by omega
    have h2 : 3 * a ≤ 3 * a ^ 2 := by nlinarith
    have h3 : 1 ≤ 4 * (3 * a ^ 2 - 3 * a + 1) := by omega
    zify [h1, h2, h3]
    ring

/-- Theorem 2: Every anomalous j = 0 prime (`p ≥ 2`, `4 * p - 1 = 3 * v^2`) satisfies
`p ≡ 1 [MOD 3]`, placing it inside the CM-splitting residue class `p ≡ 1 (mod 3)`. -/
theorem anomalous_mod_three (p v : ℕ) (hp : 1 ≤ p) (h : 4 * p - 1 = 3 * v ^ 2) :
    p % 3 = 1 := by
  rcases (anomalous_j0_iff p v hp).mp h with ⟨a, ha, _, rfl⟩
  have hle : 3 * a ≤ 3 * a ^ 2 := by nlinarith
  have hfac : 3 * a ^ 2 - 3 * a = 3 * (a ^ 2 - a) := by
    zify [hle, show a ≤ a ^ 2 by nlinarith]
    ring
  omega

/-- Theorem 3: Upper bound on the anomalous j = 0 parameter `a`: if `p = 3*a^2 - 3*a + 1 < 2^k`
with `a ≥ 1`, then `3 * (a - 1)^2 < 2^k`, bounding the number of anomalous primes below `2^k`
by `O(2^(k/2))`. -/
theorem anomalous_param_bound (a k : ℕ) (ha : 1 ≤ a) (hlt : 3 * a ^ 2 - 3 * a + 1 < 2 ^ k) :
    3 * (a - 1) ^ 2 < 2 ^ k := by
  have hle : 3 * (a - 1) ^ 2 ≤ 3 * a ^ 2 - 3 * a + 1 := by
    have h1 : 3 * a ≤ 3 * a ^ 2 := by nlinarith
    zify [ha, h1]
    nlinarith
  omega

/-- Theorem 4: Trace condition for anomaly: for `r = p + 1 - t` over `ℤ`,
`r = p` holds if and only if `t = 1`. -/
theorem r_eq_p_iff_t_eq_one (p r t : ℤ) (h : r = p + 1 - t) :
    r = p ↔ t = 1 := by
  omega

/-- Theorem 5: Distinct primes `p ≠ r` are coprime (`Nat.Coprime p r`). -/
theorem distinct_primes_coprime (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) :
    Nat.Coprime p r :=
  (Nat.coprime_primes hp hr).mpr hne

/-- Theorem 6 (Precision correction on Criterion 1): For distinct primes `p ≠ r`,
`p` IS nonzero (hence invertible) in the prime field `ZMod r`. The true algebraic
obstruction to Smart's lift is NOT non-invertibility of `p` mod `r`, but rather
that `gcd(p, r) = 1` kills both `[p]P ∈ E_1` and every homomorphism between
`p`-primary `E_1/E_2 ≅ ZMod p` and `r`-primary `E(F_p) ≅ ZMod r`. -/
theorem p_ne_zero_in_zmod_r (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) :
    (p : ZMod r) ≠ 0 := by
  intro h0
  have hdvd : r ∣ p := (ZMod.natCast_eq_zero_iff p r).mp h0
  rcases hp.eq_one_or_self_of_dvd r hdvd with h1 | hEq
  · exact hr.ne_one h1
  · exact hne hEq.symm

/-- Theorem 7 (Homomorphism obstruction, forward): For coprime `p, r`, every additive
group homomorphism `f : ZMod p →+ ZMod r` (e.g. from the formal-group quotient
`E_1/E_2 ≅ ZMod p` to the ECDLP scalar ring `ZMod r`) is identically zero. -/
theorem hom_zmod_p_to_zmod_r_eq_zero (p r : ℕ) (hcop : Nat.Coprime p r)
    (f : ZMod p →+ ZMod r) (x : ZMod p) : f x = 0 := by
  have hp0 : (p : ℕ) • f x = 0 := by
    rw [← map_nsmul]
    have hx0 : (p : ℕ) • x = 0 := by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hx0, map_zero]
  have hr0 : (r : ℕ) • f x = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have h1 : addOrderOf (f x) ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hp0
  have h2 : addOrderOf (f x) ∣ r := addOrderOf_dvd_of_nsmul_eq_zero hr0
  have hgcd : addOrderOf (f x) ∣ Nat.gcd p r := Nat.dvd_gcd h1 h2
  rw [hcop.gcd_eq_one] at hgcd
  have ho1 : addOrderOf (f x) = 1 := Nat.dvd_one.mp hgcd
  have h1s : (1 : ℕ) • f x = 0 := by
    rw [← ho1]
    exact addOrderOf_nsmul_eq_zero (f x)
  simpa using h1s

/-- Theorem 8 (Homomorphism obstruction, reverse): For coprime `p, r`, every additive
group homomorphism `g : ZMod r →+ ZMod p` is identically zero. -/
theorem hom_zmod_r_to_zmod_p_eq_zero (p r : ℕ) (hcop : Nat.Coprime p r)
    (g : ZMod r →+ ZMod p) (x : ZMod r) : g x = 0 :=
  hom_zmod_p_to_zmod_r_eq_zero r p hcop.symm g x

/-- Theorem 9 (Kernel-of-reduction miss): In any additive commutative group `G`
(in particular `E(F_p)`), if `P` has exact prime order `r` and `p` is a prime with
`p ≠ r`, then `p • P ≠ 0`. Hence `[p]P` does NOT reduce to `O` mod `p`, so `[p]P_tilde`
lies outside the formal-group kernel `E_1(Q_p)`. -/
theorem p_smul_ne_zero_of_prime_order {G : Type} [AddCommGroup G]
    (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (P : G) (hord : addOrderOf P = r) :
    p • P ≠ 0 := by
  intro h0
  have hdvd : r ∣ p := by
    rw [← hord]
    exact addOrderOf_dvd_of_nsmul_eq_zero h0
  rcases hp.eq_one_or_self_of_dvd r hdvd with h1 | hEq
  · exact hr.ne_one h1
  · exact hne hEq.symm

/-- Theorem 10 (Lift-arbitrariness obstruction for `[r]Q_tilde` when `p ≠ r`):
For distinct primes `p ≠ r`, multiplication by `(r : ZMod p)` is surjective onto
`ZMod p`. Thus shifting the Hensel lift `Q_tilde` by `R ∈ E_1` shifts `L([r]Q_tilde)/p`
by `r * (L(R)/p) mod p`, which sweeps all of `ZMod p` and completely erases `n mod r`. -/
theorem r_mul_surjective_mod_p (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) :
    Function.Surjective (fun delta : ZMod p => (r : ZMod p) * delta) := by
  have : Fact p.Prime := ⟨hp⟩
  have hr0 : (r : ZMod p) ≠ 0 := p_ne_zero_in_zmod_r r p hr hp hne.symm
  intro target
  refine ⟨(r : ZMod p)⁻¹ * target, ?_⟩
  dsimp only
  rw [← mul_assoc, mul_inv_cancel₀ hr0, one_mul]

/-- Theorem 11 (Complete non-anomalous Smart-lift delimitation bundle):
Whenever `p` and `r` are primes with `r = p + 1 - t` (`t ≠ 1`), all five algebraic
delimitation barriers hold simultaneously. -/
theorem non_anomalous_smart_delimitation (p r : ℕ) (t : ℤ)
    (hp : p.Prime) (hr : r.Prime) (hcard : (r : ℤ) = (p : ℤ) + 1 - t) (ht : t ≠ 1) :
    p ≠ r ∧
    Nat.Coprime p r ∧
    (p : ZMod r) ≠ 0 ∧
    (∀ f : ZMod p →+ ZMod r, ∀ x : ZMod p, f x = 0) ∧
    (∀ g : ZMod r →+ ZMod p, ∀ x : ZMod r, g x = 0) ∧
    (∀ {G : Type} [AddCommGroup G] (P : G), addOrderOf P = r → p • P ≠ 0) ∧
    Function.Surjective (fun delta : ZMod p => (r : ZMod p) * delta) := by
  have hne_z : (r : ℤ) ≠ (p : ℤ) := by
    intro hEq
    exact ht ((r_eq_p_iff_t_eq_one p r t hcard).mp hEq)
  have hne : p ≠ r := by
    intro hEq
    exact hne_z (by exact_mod_cast hEq.symm)
  have hcop : Nat.Coprime p r := distinct_primes_coprime p r hp hr hne
  refine ⟨hne, hcop, p_ne_zero_in_zmod_r p r hp hr hne,
    hom_zmod_p_to_zmod_r_eq_zero p r hcop,
    hom_zmod_r_to_zmod_p_eq_zero p r hcop,
    fun P hord => p_smul_ne_zero_of_prime_order p r hp hr hne P hord,
    r_mul_surjective_mod_p p r hp hr hne⟩

end ECDLP.R994.Delimitation
