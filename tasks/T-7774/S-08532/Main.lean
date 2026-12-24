import Mathlib

/-!
# ECDLP.R984.H2 — TwistInvalidCurveBarrier.2 (task T-7774)

Machine-checked companion for ECDLP.R984.H2: curve/twist order coprimality and
twist-recovery uniqueness for short Weierstrass curves `E / F_p` and quadratic
twists `E^d / F_p`.

Notation (standard): for an elliptic curve `E / F_p` over a prime field with
`p` prime, write `t` for the trace of Frobenius, `r = p + 1 - t` for the group
order `#E(F_p)` and `N' = p + 1 + t` for the order `#E^d(F_p)` of the
quadratic twist.  Hasse's bound is `t^2 <= 4 * p`.

Content:
1. `h2_coprime`: for prime `p > 13`, prime curve order `r > 3` and Hasse-valid
   trace `t`, the twist order `N' = p + 1 + t` is coprime to `r`.
   Proof route (as planned): `r + N' = 2 * (p + 1)`; if `r ∣ N'` then
   `r ∣ 2 * (p + 1)` and, since `r` is an odd prime (`r > 3`), `r ∣ p + 1`;
   then `t = p + 1 - r` is divisible by `r`.  Writing `p + 1 = r * k`:
   `k = 1` makes `r = p + 1` an even prime, impossible; `k ≥ 2` forces
   `t ≥ r > 0`, hence `p + 1 = r + t ≤ 2 * t` and
   `(p+1)^2 ≤ 4 * t^2 ≤ 16 * p`, which fails for `p ≥ 14`
   (`(p+1)^2 = p^2 + 2*p + 1 ≥ 14*p + 2*p + 1 = 16*p + 1`).  So no Hasse-valid
   instance with `p > 13` can have `gcd(r, N') > 1`.
2. `h2_unique`: twist-recovery uniqueness — if `r ≤ N'` (equivalently `t ≥ 0`,
   see `r_le_N'_iff_t_nonneg`), then `k1 < r`, `k2 < r` and
   `k1 % N' = k2 % N'` imply `k1 = k2`.  Hence an unvalidated x-only twist
   oracle that leaks `k mod N'` determines `k < r` uniquely whenever
   `N' ≥ r`: there is no aliasing inside `[0, r)`.
3. `no_element_of_order_r`: group-theoretic obstruction used to rule out
   nontrivial transfers — a finite group of order `N'` with
   `gcd(r, N') = 1` carries no element of order `r` (so no subgroup of order
   `r`, hence no injective image of a group of order `r`, ruling out any
   nontrivial homomorphic embedding of the curve group into the twist group).
4. `tiny_exception`, `tiny_exception_hypotheses`: the boundary case `p = 13`,
   `r = 7`, `t = 7` is Hasse-valid (`49 ≤ 52`) with twist order
   `N' = 21 = 3 * 7`, and there `gcd(7, 21) = 7 ≠ 1`; it is exactly the case
   excluded by the hypothesis `13 < p`.

Scope: this file proves arithmetic statements about the *orders* `r` and `N'`
and about recovery of a scalar `k < r` from `k mod N'`.  It does not claim any
sub-`sqrt(r)` algorithm for a *validated* prime-order ECDLP instance; it
isolates why *unvalidated* x-only coordinate transfer (Fouque–Lercier–Réal–
Valette style twist attacks) is uniquely determined by leakage mod the twist
order, while a validated prime-order ECDLP stays at generic cost.
-/

namespace ECDLP.R984

/-- The curve order `r` and the twist order `N'` sum to `2 * (p + 1)`. -/
theorem twist_orders_sum {p r N' : ℕ} {t : ℤ}
    (hr : (r : ℤ) = (p : ℤ) + 1 - t)
    (hN : (N' : ℤ) = (p : ℤ) + 1 + t) :
    r + N' = 2 * (p + 1) := by omega

/-- **ECDLP.R984.H2, part 1.**  For prime `p > 13`, prime `r > 3` with
`r = p + 1 - t` and Hasse bound `t^2 ≤ 4 * p`, the twist order
`N' = p + 1 + t` is coprime to `r`. -/
theorem h2_coprime {p r N' : ℕ} {t : ℤ}
    (hp : Nat.Prime p) (hp13 : 13 < p)
    (hr : Nat.Prime r) (hr3 : 3 < r)
    (hhasse : t ^ 2 ≤ (4 : ℤ) * (p : ℤ))
    (hr' : (r : ℤ) = (p : ℤ) + 1 - t)
    (hN' : (N' : ℤ) = (p : ℤ) + 1 + t) :
    Nat.Coprime r N' := by
  rw [Nat.Prime.coprime_iff_not_dvd hr]
  intro hdvd
  have hsumn : r + N' = 2 * (p + 1) := by omega
  have hd2 : r ∣ 2 * (p + 1) := by
    rw [← hsumn]
    exact dvd_add (Nat.dvd_refl r) hdvd
  -- `r` is odd and divides `2 * (p + 1)`, hence it divides `p + 1`
  -- (manual parity argument, no `Nat.Prime.dvd_mul` needed).
  have hr_odd : r % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hr with hh | hh
    · exact absurd hh (by omega)
    · exact hh
  obtain ⟨c, hc⟩ : ∃ c : ℕ, r * c = 2 * (p + 1) :=
    ⟨2 * (p + 1) / r, Nat.mul_div_cancel' hd2⟩
  have hcpar : c % 2 = 0 := by
    rcases Nat.lt_or_ge (c % 2) 1 with h0 | h0
    · omega
    · have hmod1 : c % 2 = 1 := by omega
      have hm2 : (r * c) % 2 = 1 := by
        rw [Nat.mul_mod, hr_odd, hmod1]
      rw [hc] at hm2
      omega
  have hc' : c = 2 * (c / 2) := by omega
  rw [hc'] at hc
  have hcomm : r * (2 * (c / 2)) = 2 * (r * (c / 2)) := by ring
  rw [hcomm] at hc
  have hcancel : p + 1 = r * (c / 2) :=
    (Nat.eq_of_mul_eq_mul_left (by omega) hc).symm
  have hd3 : r ∣ p + 1 := ⟨c / 2, hcancel⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p + 1 = r * k :=
    ⟨(p + 1) / r, (Nat.mul_div_cancel' hd3).symm⟩
  have hpge : (14 : ℕ) ≤ p := by omega
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simp at hk
    · exact h0
  have htk : (t : ℤ) = (r : ℤ) * ((k : ℤ) - 1) := by
    have h1 : (t : ℤ) = (p : ℤ) + 1 - (r : ℤ) := by omega
    have h2 : ((p : ℕ) : ℤ) + 1 = (r : ℤ) * (k : ℤ) := by exact_mod_cast hk
    rw [h1, h2]
    ring
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · -- Case `k = 1`: then `r = p + 1` is even, contradicting primality of `r`.
    have hk1' : k = 1 := by omega
    rw [hk1'] at hk
    simp at hk
    have hpodd : p % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hp with hh | hh
      · exact absurd hh (by omega)
      · exact hh
    have h2d : (2 : ℕ) ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    rw [hk] at h2d
    rcases hr.eq_one_or_self_of_dvd 2 h2d with hh | hh
    · omega
    · omega
  · -- Case `k ≥ 2`: `t = r * (k - 1) ≥ r > 0`, so `(p+1)^2 ≤ 4 * t^2 ≤ 16 * p`,
    -- contradicting `(p+1)^2 ≥ 16 * p + 1` for `p ≥ 14`.
    have hr01 : (0 : ℤ) ≤ (r : ℤ) := by omega
    have hon : (1 : ℤ) ≤ (k : ℤ) - 1 := by omega
    have hm : (r : ℤ) * (1 : ℤ) ≤ (r : ℤ) * ((k : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left hon hr01
    have htr : (r : ℤ) ≤ t := by
      rw [htk]
      simpa using hm
    have ht0 : (0 : ℤ) ≤ t := le_trans hr01 htr
    have htn : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht0
    have hpsum : p + 1 = r + t.toNat := by omega
    have hrtn : r ≤ t.toNat := by omega
    have hp2tn : p + 1 ≤ 2 * t.toNat := by omega
    have htn2 : (t.toNat : ℕ) ^ 2 ≤ 4 * p := by
      have h1 : ((t.toNat : ℕ) : ℤ) ^ 2 ≤ (4 : ℤ) * ((p : ℕ) : ℤ) := by
        rw [htn]
        exact hhasse
      exact_mod_cast h1
    have hsq1 : (p + 1) ^ 2 ≤ (2 * t.toNat) ^ 2 := by
      first
        | exact Nat.pow_le_pow_left hp2tn 2
        | exact Nat.pow_le_pow_left hp2tn
        | nlinarith
    have hsq1' : (p + 1) ^ 2 ≤ 4 * t.toNat ^ 2 := by
      have he : (2 * t.toNat) ^ 2 = 4 * t.toNat ^ 2 := by ring
      calc (p + 1) ^ 2 ≤ (2 * t.toNat) ^ 2 := hsq1
        _ = 4 * t.toNat ^ 2 := he
    have hsq2 : 4 * t.toNat ^ 2 ≤ 16 * p := by
      calc 4 * t.toNat ^ 2 ≤ 4 * (4 * p) := by nlinarith
        _ = 16 * p := by ring
    have hfinal : (p + 1) ^ 2 ≤ 16 * p := le_trans hsq1' hsq2
    have hexp : (p + 1) ^ 2 = p * p + 2 * p + 1 := by ring
    rw [hexp] at hfinal
    have pp : (14 : ℕ) * p ≤ p * p := by
      have h0 : (0 : ℕ) ≤ p := Nat.zero_le _
      nlinarith
    nlinarith

/-- **ECDLP.R984.H2, part 2.**  Twist-recovery uniqueness: if `r ≤ N'`,
then the map `k ↦ k % N'` is injective on `[0, r)` — in fact it is the
identity there.  Hence a twist oracle leaking `k % N'` uniquely determines
any secret `k < r`. -/
theorem h2_unique {r N' k1 k2 : ℕ}
    (hr3 : 3 < r) (hrN : r ≤ N')
    (hk1 : k1 < r) (hk2 : k2 < r)
    (hmod : k1 % N' = k2 % N') : k1 = k2 := by
  have hlt1 : k1 < N' := lt_of_lt_of_le hk1 hrN
  have hlt2 : k2 < N' := lt_of_lt_of_le hk2 hrN
  have e1 : k1 % N' = k1 := Nat.mod_eq_of_lt hlt1
  have e2 : k2 % N' = k2 := Nat.mod_eq_of_lt hlt2
  rw [e1, e2] at hmod
  exact hmod

/-- The side condition `r ≤ N'` is equivalent to `t ≥ 0`
(the twist is the larger of the two orders exactly when the trace is
nonnegative). -/
theorem r_le_N'_iff_t_nonneg {p r N' : ℕ} {t : ℤ}
    (hr' : (r : ℤ) = (p : ℤ) + 1 - t)
    (hN' : (N' : ℤ) = (p : ℤ) + 1 + t) :
    r ≤ N' ↔ 0 ≤ t := by omega

/-- Group-theoretic obstruction: a finite group of order `N'` coprime to `r`
has no element of order `r`.  Consequently a nontrivial homomorphic image of
a group of order `r` (e.g. the curve group `E(F_p)`) cannot embed in it, so
no nontrivial group homomorphism of the curve group lands in the twist group
when `gcd(r, N') = 1`. -/
theorem no_element_of_order_r {G : Type*} [Group G] [Fintype G] {r N' : ℕ}
    (hr3 : 3 < r) (hcard : Fintype.card G = N') (hcop : Nat.Coprime r N') :
    ∀ g : G, orderOf g ≠ r := by
  intro g hg
  have hdvd : r ∣ Nat.gcd r N' := by
    have hd1 : orderOf g ∣ Fintype.card G := orderOf_dvd_card
    have hrd : r ∣ orderOf g := by
      first
        | rw [hg]
        | rw [hg]; exact dvd_refl r
        | exact hg ▸ dvd_refl (orderOf g)
    have hc : r ∣ Fintype.card G := dvd_trans hrd hd1
    exact Nat.dvd_gcd (Nat.dvd_refl r) (by rw [← hcard]; exact hc)
  have hcop' : Nat.gcd r N' = 1 := hcop
  rw [hcop'] at hdvd
  have hle : r ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hdvd
  omega

/-- **ECDLP.R984.H2** (packaged): coprimality of curve and twist orders
together with exact twist-recovery uniqueness when `r ≤ N'`. -/
theorem H2 {p r N' : ℕ} {t : ℤ}
    (hp : Nat.Prime p) (hp13 : 13 < p)
    (hr : Nat.Prime r) (hr3 : 3 < r)
    (hhasse : t ^ 2 ≤ (4 : ℤ) * (p : ℤ))
    (hr' : (r : ℤ) = (p : ℤ) + 1 - t)
    (hN' : (N' : ℤ) = (p : ℤ) + 1 + t) :
    Nat.Coprime r N' ∧
      (r ≤ N' → ∀ k1 k2 : ℕ, k1 < r → k2 < r → k1 % N' = k2 % N' → k1 = k2) :=
  ⟨h2_coprime hp hp13 hr hr3 hhasse hr' hN',
   fun hrN k1 k2 hk1 hk2 hm => h2_unique hr3 hrN hk1 hk2 hm⟩

/-- The unique tiny Hasse-valid exception excluded by `13 < p`:
`p = 13`, `r = 7`, `t = 7`, twist order `N' = 21 = 3 * 7`,
and indeed `gcd(7, 21) = 7 ≠ 1`. -/
theorem tiny_exception : ¬ Nat.Coprime 7 21 := by decide

/-- The exceptional parameters `p = 13, r = 7, t = 7` satisfy every hypothesis
of `h2_coprime` except `13 < p` (they satisfy the relaxed `13 ≤ p`), showing
the lower bound on `p` in H2 is sharp. -/
theorem tiny_exception_hypotheses :
    Nat.Prime 13 ∧ Nat.Prime 7 ∧ (3 : ℕ) < 7 ∧
      ((7 : ℤ) ^ 2 ≤ (4 : ℤ) * (13 : ℤ)) ∧
      ((7 : ℤ) = ((13 : ℕ) : ℤ) + 1 - 7) ∧
      ((21 : ℤ) = ((13 : ℕ) : ℤ) + 1 + 7) ∧
      ¬ Nat.Coprime 7 21 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    tiny_exception⟩

end ECDLP.R984
