import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace ECDLP.T0104.CharEmbedBarrier

section HomomorphismNonLeakage

/-- Any additive-to-multiplicative homomorphism `ψ` from an element `P` of prime additive
order `r` into a group `H` of exponent `m` (satisfying `∀ y : H, y ^ m = 1`, such as
`H = (ZMod p)ˣ` with `m = p - 1`, or `μ_2, μ_3, μ_6`) is identically trivial on `⟨P⟩`
whenever `¬ (r ∣ m)`. Thus no character or multiplicative homomorphism into `F_pˣ` can
leak any discrete-log information about `n` when `r ∤ (p - 1)`. -/
theorem hom_to_coprime_exponent_trivial
    {G H : Type*} [AddCommGroup G] [Group H]
    (ψ : Multiplicative G →* H) {P : G} {r m : ℕ}
    (hr : Nat.Prime r)
    (hord : addOrderOf P = r)
    (hexp : ∀ y : H, y ^ m = 1)
    (hcop : ¬ r ∣ m) :
    ∀ n : ℕ, ψ (Multiplicative.ofAdd (n • P)) = 1 := by
  have hP1 : ψ (Multiplicative.ofAdd P) = 1 := by
    have hr1 : (ψ (Multiplicative.ofAdd P)) ^ r = 1 := by
      rw [← map_pow]
      have hpr : (Multiplicative.ofAdd P) ^ r = 1 := by
        change Multiplicative.ofAdd (r • P) = Multiplicative.ofAdd 0
        rw [← hord, addOrderOf_nsmul_eq_zero]
      rw [hpr, map_one]
    have hdvd_r : orderOf (ψ (Multiplicative.ofAdd P)) ∣ r :=
      orderOf_dvd_of_pow_eq_one hr1
    have hdvd_m : orderOf (ψ (Multiplicative.ofAdd P)) ∣ m :=
      orderOf_dvd_of_pow_eq_one (hexp _)
    rcases (Nat.dvd_prime hr).mp hdvd_r with h1 | hEq
    · exact orderOf_eq_one_iff.mp h1
    · exfalso
      rw [hEq] at hdvd_m
      exact hcop hdvd_m
  intro n
  have hpow : Multiplicative.ofAdd (n • P) = (Multiplicative.ofAdd P) ^ n := rfl
  rw [hpow, map_pow, hP1, one_pow]

end HomomorphismNonLeakage

section UnconditionalEmbeddingDegreeBarriers

/-- Auxiliary parity lemma: any odd prime `r` dividing an even natural number `2 * k`
satisfies `2 * r ≤ 2 * k` when `k > 0`. -/
theorem odd_prime_dvd_even_le {r m : ℕ} (hr : Nat.Prime r) (hr2 : r ≠ 2)
    (heven : 2 ∣ m) (hmpos : 0 < m) (hdvd : r ∣ m) :
    2 * r ≤ m := by
  rcases hdvd with ⟨q, hq⟩
  have hqpos : 0 < q := by
    by_contra h
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    omega
  have h2dvd_rq : 2 ∣ r * q := by rwa [← hq]
  have h2ndvd_r : ¬ 2 ∣ r := by
    intro h2r
    rcases (Nat.dvd_prime hr).mp h2r with h1 | h2
    · omega
    · exact hr2 h2.symm
  have h2dvd_q : 2 ∣ q := (Nat.Prime.dvd_mul Nat.prime_two).mp h2dvd_rq |>.resolve_left h2ndvd_r
  have hqge2 : 2 ≤ q := Nat.le_of_dvd hqpos h2dvd_q
  calc
    2 * r = r * 2 := by ring
    _ ≤ r * q := Nat.mul_le_mul_left r hqge2
    _ = m := hq.symm

/-- Unconditional impossibility of embedding degree `k = 1` (`r ∣ p - 1`) for EVERY
prime-order elliptic curve over a prime `p ≥ 11` satisfying Hasse's bound
`(p + 1 - r)^2 ≤ 4 * p`: implies `r ∤ (p - 1)` and hence `Hom(E(F_p), F_pˣ) = {1}`. -/
theorem prime_order_no_embed_deg_1 {p r : ℕ}
    (hp : Nat.Prime p) (hp11 : 11 ≤ p)
    (hr : Nat.Prime r)
    (hhasse : ((p : ℤ) + 1 - r) ^ 2 ≤ 4 * p) :
    ¬ r ∣ (p - 1) := by
  intro hdvd
  have hp_odd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by omega
    exact (Nat.Prime.eq_two_or_odd hp).resolve_left hne2
  have heven : 2 ∣ (p - 1) := by omega
  have hr_ne_2 : r ≠ 2 := by
    intro hr2
    rw [hr2] at hhasse
    norm_num at hhasse
    have hpz : (11 : ℤ) ≤ p := by exact_mod_cast hp11
    nlinarith
  have h2r : 2 * r ≤ p - 1 := odd_prime_dvd_even_le hr hr_ne_2 heven (by omega) hdvd
  have h2rz : (2 : ℤ) * r ≤ (p : ℤ) - 1 := by omega
  have hpz : (11 : ℤ) ≤ p := by exact_mod_cast hp11
  nlinarith

/-- Unconditional impossibility of embedding degree `k = 2` (`r ∣ p + 1`) for EVERY
prime-order elliptic curve over a prime `p ≥ 14` satisfying Hasse's bound
`(p + 1 - r)^2 ≤ 4 * p`: combined with `prime_order_no_embed_deg_1`, every prime-order
curve over `p ≥ 14` has embedding degree `ord_r(p) ≥ 3` unconditionally. -/
theorem prime_order_no_embed_deg_2 {p r : ℕ}
    (hp : Nat.Prime p) (hp14 : 14 ≤ p)
    (hr : Nat.Prime r)
    (hhasse : ((p : ℤ) + 1 - r) ^ 2 ≤ 4 * p) :
    ¬ r ∣ (p + 1) := by
  intro hdvd
  have hp_odd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by omega
    exact (Nat.Prime.eq_two_or_odd hp).resolve_left hne2
  have heven : 2 ∣ (p + 1) := by omega
  have hr_ne_2 : r ≠ 2 := by
    intro hr2
    rw [hr2] at hhasse
    norm_num at hhasse
    have hpz : (14 : ℤ) ≤ p := by exact_mod_cast hp14
    nlinarith
  have h2r : 2 * r ≤ p + 1 := odd_prime_dvd_even_le hr hr_ne_2 heven (by omega) hdvd
  have h2rz : (2 : ℤ) * r ≤ (p : ℤ) + 1 := by omega
  have hpz : (14 : ℤ) ≤ p := by exact_mod_cast hp14
  nlinarith

end UnconditionalEmbeddingDegreeBarriers

section J0CMNormAndAnomalousLocus

/-- Every `j = 0` curve over a prime `p ≡ 1 (mod 3)` satisfying the `D = -3` CM norm
equation `4 * p = t^2 + 3 * v^2` is strictly ordinary (`t ≠ 0`). -/
theorem j0_ordinary_over_one_mod_three {p t v : ℤ}
    (hp3 : p % 3 = 1) (hcm : 4 * p = t ^ 2 + 3 * v ^ 2) :
    t ≠ 0 := by
  intro ht
  rw [ht] at hcm
  omega

/-- Exact anomalous (`r = p`) characterization on `j = 0` CM curves:
for `r = p + 1 - t` and `4 * p = t^2 + 3 * v^2`, `r = p` holds iff `t = 1`, which
forces the sparse quadratic Diophantine condition `4 * p - 1 = 3 * v^2`. -/
theorem j0_anomalous_diophantine_iff {p t v r : ℤ}
    (hord : r = p + 1 - t) (hcm : 4 * p = t ^ 2 + 3 * v ^ 2) :
    r = p → t = 1 ∧ 4 * p - 1 = 3 * v ^ 2 := by
  intro hrp
  have ht1 : t = 1 := by linarith
  refine ⟨ht1, ?_⟩
  rw [ht1] at hcm
  linarith

/-- Non-anomalous certificate: if `4 * p - 1 ≠ 3 * v^2` (as holds for all non-anomalous
pseudo-Mersenne `j = 0` curves), then `r ≠ p` (Smart's `p`-adic attack does not apply). -/
theorem j0_non_anomalous_of_ne {p t v r : ℤ}
    (hord : r = p + 1 - t) (hcm : 4 * p = t ^ 2 + 3 * v ^ 2)
    (hne : 4 * p - 1 ≠ 3 * v ^ 2) :
    r ≠ p := by
  intro hrp
  exact hne (j0_anomalous_diophantine_iff hord hcm hrp).2

end J0CMNormAndAnomalousLocus

section CubicCharacterMod9Dichotomy

variable {F : Type*} [Field F]

/-- Case `p ≡ 1 (mod 9)` (`(p - 1) / 3 = 3 * q`): for any cube root of unity `β` (`β^3 = 1`),
`χ_3(β) = β^(3*q) = 1`, so the cubic character `χ_3(x) = x^((p-1)/3)` is strictly invariant
across the CM orbit `{x, β * x, β^2 * x}`. -/
theorem cubic_char_orbit_invariant_mod9 {beta : F} (h3 : beta ^ 3 = 1) (q : ℕ) (x : F) :
    (beta * x) ^ (3 * q) = x ^ (3 * q) ∧ (beta ^ 2 * x) ^ (3 * q) = x ^ (3 * q) := by
  have hb : beta ^ (3 * q) = 1 := by
    rw [pow_mul, h3, one_pow]
  have hb2 : (beta ^ 2) ^ (3 * q) = 1 := by
    calc
      (beta ^ 2) ^ (3 * q) = (beta ^ 3) ^ (2 * q) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ = 1 ^ (2 * q) := by rw [h3]
      _ = 1 := one_pow _
  refine ⟨?_, ?_⟩
  · rw [mul_pow, hb, one_mul]
  · rw [mul_pow, hb2, one_mul]

/-- Case `p ≡ 4 (mod 9)` (`(p - 1) / 3 = 3 * q + 1`) and `p ≡ 7 (mod 9)` (`3 * q + 2`):
for a primitive cube root `β` (`β^3 = 1`, `β ≠ 1`), `χ_3(β) = β` (resp. `β^2`), which is
`≠ 1`, so the three elements `{x, β * x, β^2 * x}` take all three distinct cubic characters
whenever `x ≠ 0` — yielding a unique algebraic cubic-residue representative per `G_6`-orbit. -/
theorem cubic_char_beta_mod9_4 {beta : F} (h3 : beta ^ 3 = 1) (q : ℕ) :
    beta ^ (3 * q + 1) = beta := by
  rw [pow_succ, pow_mul, h3, one_pow, one_mul]

theorem cubic_char_beta_mod9_7 {beta : F} (h3 : beta ^ 3 = 1) (q : ℕ) :
    beta ^ (3 * q + 2) = beta ^ 2 := by
  rw [pow_add, pow_mul, h3, one_pow, one_mul]

/-- Exact multiplicativity of `χ_3(z) = z^e` on `x`-orbits:
`(β * x)^e = β^e * x^e` and `(β^2 * x)^e = (β^e)^2 * x^e`. -/
theorem cubic_char_orbit_equivariant (beta x : F) (e : ℕ) :
    (beta * x) ^ e = beta ^ e * x ^ e ∧
    (beta ^ 2 * x) ^ e = (beta ^ e) ^ 2 * x ^ e := by
  refine ⟨mul_pow beta x e, ?_⟩
  rw [mul_pow, ← pow_mul, mul_comm 2 e, pow_mul]

end CubicCharacterMod9Dichotomy

end ECDLP.T0104.CharEmbedBarrier
