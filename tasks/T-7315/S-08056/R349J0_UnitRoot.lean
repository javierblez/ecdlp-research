/-
T-7315 (J0-ASD-UnitRoot.3, reduction wave R878 over T-0104): uniqueness of the
p-adic Frobenius unit root modulo p^m on ordinary j = 0 curves, and assembly of
the Level-1 / Level-2 Atkin-Swinnerton-Dyer (ASD) extraction pipeline.

Context. For an ordinary j = 0 curve E_b : y^2 = x^3 + b over F_p (p = 6m + 1)
the invariant differential omega = dx/(2y) = sum_{k>=0} binom(3k,k) b^k z^(6k) dz
has Level-1 ASD coefficient c_p = binom(3m,m) b^m (p = 6m+1) with c_p == t (mod p)
(the Hasse-Witt congruence, t the Frobenius trace), and Level-2 congruence
c_{p^2} - t*c_p + p == 0 (mod p^2). The Dwork-Honda ratio
alpha = c_{p^2} * c_p^{-1} (mod p^2) then satisfies alpha == t (mod p) and
alpha^2 - t*alpha + p == 0 (mod p^2). H1 certifies gcd(p, c_p) = 1 so the ratio
exists; H2 certifies the extraction; H3 certifies that the unit root is unique
to arbitrary p-adic precision p^m, which is what makes alpha a well-defined
curve-only invariant (it depends on b alone, not on any point or scalar).

All proofs below are elementary Bezout-certificate manipulations over Int.
-/
import Mathlib

namespace ECDLP.R349J0

/-- Bezout cancellation: if p is coprime to u and p divides u * d, then p divides d. -/
theorem dvd_of_coprime_mul {p u d : Int} (hcop : IsCoprime p u) (hd : p ∣ u * d) : p ∣ d := by
  obtain ⟨x, y, hbez⟩ := hcop
  obtain ⟨w, hw⟩ := hd
  refine ⟨x * d + y * w, ?_⟩
  have h2 : d * (x * p + y * u) = p * (x * d + y * w) := by
    linear_combination y * hw
  rw [← h2, hbez, mul_one]

/-- Subtraction compatibility of divisibility, via explicit witnesses. -/
theorem dvd_sub_thr {p x y : Int} (hx : p ∣ x) (hy : p ∣ y) : p ∣ x - y := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a - b, by linear_combination ha - hb⟩

/-- Coprimality extends to powers of the first argument (Bezout identity product). -/
theorem isCoprime_pow_left {p u : Int} (hcop : IsCoprime p u) :
    ∀ n : ℕ, IsCoprime (p ^ n) u := by
  intro n
  induction n with
  | zero => exact ⟨1, 0, by rw [pow_zero, one_mul, zero_mul, add_zero]⟩
  | succ n ih =>
    obtain ⟨x, y, hx⟩ := ih
    obtain ⟨s, r, hs⟩ := hcop
    refine ⟨x * s, x * r * p ^ n + y * s * p + y * r * u, ?_⟩
    linear_combination hx * (s * p + r * u) + hs

/-- Cancellation at prime powers: IsCoprime p u and p^m ∣ u * d together imply p^m ∣ d. -/
theorem dvd_of_coprime_mul_pow {p u : Int} :
    ∀ m : ℕ, ∀ d : Int, IsCoprime p u → (p ^ m ∣ u * d) → p ^ m ∣ d := by
  intro m
  induction m with
  | zero => intro d _ _; exact ⟨d, by rw [pow_zero, one_mul]⟩
  | succ m ih =>
    intro d hcop hd
    by_cases hp0 : p = 0
    · subst hp0
      obtain ⟨x, y, hbez⟩ := hcop
      simp at hbez
      have hu0 : u ≠ 0 := by rintro rfl; simp at hbez
      obtain ⟨k, hk⟩ := hd
      rw [zero_pow (show m + 1 ≠ 0 by omega), zero_mul] at hk
      rcases mul_eq_zero.mp hk with h | h
      · exact absurd h hu0
      · exact ⟨0, by rw [h, mul_zero]⟩
    · have hne : p ≠ 0 := hp0
      obtain ⟨q, hq⟩ := hd
      have hpd : p ∣ u * d := ⟨p ^ m * q, by linear_combination hq⟩
      obtain ⟨d1, hd1⟩ := dvd_of_coprime_mul hcop hpd
      have heq : p * (u * d1) = p * (p ^ m * q) := by
        calc p * (u * d1) = u * (p * d1) := by ring
          _ = u * d := by rw [hd1]
          _ = p ^ (m + 1) * q := hq
          _ = p * (p ^ m * q) := by ring
      have hkey : u * d1 = p ^ m * q := mul_left_cancel₀ hne heq
      have hd' : p ^ m ∣ u * d1 := ⟨q, hkey⟩
      obtain ⟨r, hr⟩ := ih d1 hcop hd'
      exact ⟨r, by rw [hd1, hr]; ring⟩

/-- H1 (T-7313): ordinary coprimality of c_p. If gcd(p, t) = 1 and c1 ≡ t (mod p),
then gcd(p, c1) = 1; applied to c1 = c_p this certifies IsCoprime p c_p because
the Level-1 ASD congruence gives c_p ≡ t (mod p). -/
theorem H1 : ∀ (p t c1 : Int), IsCoprime p t → (p ∣ c1 - t) → IsCoprime p c1 := by
  intro p t c1 hcop hdvd
  obtain ⟨x, y, hbez⟩ := hcop
  obtain ⟨s, hs⟩ := hdvd
  have hs' : c1 = t + p * s := by linarith
  refine ⟨x - y * s, y, ?_⟩
  have h2 : (x - y * s) * p + y * c1 = x * p + y * t := by rw [hs']; ring
  rw [h2]
  exact hbez

/-- H2 (T-7314): Dwork-Honda unit-root extraction. If c1 ≡ t (mod p),
c2 ≡ t*c1 - p (mod p^2) and alpha ≡ c2 * c1^{-1} (mod p^2), then
alpha ≡ t (mod p) and alpha^2 - t*alpha + p ≡ 0 (mod p^2). -/
theorem H2 : ∀ (p t c1 c2 al : Int), IsCoprime p t → (p ∣ c1 - t) →
    (p ^ 2 ∣ c2 - t * c1 + p) → (p ^ 2 ∣ c1 * al - c2) →
    (p ∣ al - t) ∧ (p ^ 2 ∣ al ^ 2 - t * al + p) := by
  intro p t c1 c2 al hcop hc1 hc2 hcc
  have hIsC : IsCoprime p c1 := H1 p t c1 hcop hc1
  obtain ⟨u, hu⟩ := hc2
  obtain ⟨v, hv⟩ := hcc
  have hsplit : c1 * (al - t) + p = (c1 * al - c2) + (c2 - t * c1 + p) := by ring
  have hkey : p ^ 2 ∣ c1 * (al - t) + p := by
    rw [hsplit, hv, hu]
    exact ⟨v + u, by ring⟩
  have hstep : p ∣ c1 * (al - t) := by
    obtain ⟨u0, hu0⟩ := hkey
    exact ⟨p * u0 - 1, by linear_combination hu0⟩
  have hAT : p ∣ al - t := dvd_of_coprime_mul hIsC hstep
  refine ⟨hAT, ?_⟩
  have hd1 : p ∣ al - c1 := by
    have h3 : al - c1 = (al - t) - (c1 - t) := by ring
    rw [h3]
    exact dvd_sub_thr hAT hc1
  obtain ⟨w, hw⟩ := hd1
  obtain ⟨w2, hw2⟩ := hAT
  have hprod : p ^ 2 ∣ (al - c1) * (al - t) := by
    refine ⟨w * w2, ?_⟩
    calc (al - c1) * (al - t) = (p * w) * (al - t) := by rw [hw]
      _ = (p * w) * (p * w2) := by rw [hw2]
      _ = p ^ 2 * (w * w2) := by ring
  have hsplit2 : al ^ 2 - t * al + p = (c1 * (al - t) + p) + (al - c1) * (al - t) := by ring
  rw [hsplit2]
  exact dvd_add hkey hprod

/-- H3 (this task): uniqueness of the p-adic Frobenius unit root to arbitrary
precision. For p, t, alpha, beta in Int and m in Nat, if IsCoprime p t,
p ∣ (alpha - t), p ∣ (beta - t), p^m ∣ (alpha^2 - t*alpha + p) and
p^m ∣ (beta^2 - t*beta + p), then p^m ∣ (alpha - beta).

Proof: f(alpha) - f(beta) = (alpha - beta) * (alpha + beta - t), and
alpha + beta - t ≡ t (mod p) is coprime to p (by H1), so the full prime power
p^m must divide the other factor alpha - beta. -/
theorem H3 : ∀ (p t al b : Int) (m : ℕ), IsCoprime p t → (p ∣ al - t) → (p ∣ b - t) →
    (p ^ m ∣ al ^ 2 - t * al + p) → (p ^ m ∣ b ^ 2 - t * b + p) → (p ^ m ∣ al - b) := by
  intro p t al b m hcop hat hbt hfa hfb
  have hcopU : IsCoprime p (b + al - t) :=
    H1 p t (b + al - t) hcop (by
      have hsum : (b + al - t) - t = (b - t) + (al - t) := by ring
      rw [hsum]
      exact dvd_add hbt hat)
  have hsplit : (b ^ 2 - t * b + p) - (al ^ 2 - t * al + p) = (b + al - t) * (b - al) := by ring
  have hprod : p ^ m ∣ (b + al - t) * (b - al) := by
    have h1 := dvd_sub_thr hfb hfa
    rw [hsplit] at h1
    exact h1
  obtain ⟨k, hk⟩ := dvd_of_coprime_mul_pow m (b - al) hcopU hprod
  refine ⟨-k, ?_⟩
  have h2 : al - b = -(b - al) := by ring
  rw [h2, hk]
  ring

/-- Main assembly (R878): the full Level-1 -> Level-2 -> uniqueness pipeline.
Given the ASD data c1 = c_p, c2 = c_{p^2} of an ordinary j = 0 curve and any
competing p-adic lift beta congruent to t mod p, the Dwork-Honda unit root
alpha = c2 * c1^{-1} (mod p^2) is congruent to t, satisfies the Frobenius
equation to precision p^2, and every other unit root beta agrees with alpha to
the precision at which beta itself satisfies the Frobenius equation. -/
theorem main : ∀ (p t c1 c2 al b : Int), IsCoprime p t → (p ∣ c1 - t) →
    (p ^ 2 ∣ c2 - t * c1 + p) → (p ^ 2 ∣ c1 * al - c2) → (p ∣ b - t) →
    (p ^ 2 ∣ b ^ 2 - t * b + p) →
    (p ∣ al - t) ∧ (p ^ 2 ∣ al ^ 2 - t * al + p) ∧ (p ^ 2 ∣ b - al) := by
  intro p t c1 c2 al b hcop hc1 hc2 hcc hbt hfb
  obtain ⟨hAT, hFA⟩ := H2 p t c1 c2 al hcop hc1 hc2 hcc
  refine ⟨hAT, hFA, ?_⟩
  obtain ⟨k, hk⟩ := H3 p t al b 2 hcop hAT hbt hFA hfb
  refine ⟨-k, ?_⟩
  have h2 : b - al = -(al - b) := by ring
  rw [h2, hk]
  ring

end ECDLP.R349J0
