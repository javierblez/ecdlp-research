import Mathlib

/-!
# Goldwasser-Kilian (1986) ECPP Primality Certificate Soundness & Quarter-Root Hasse Barrier

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only, no `native_decide`
or `#` commands) proving:
1. **Exact square-root-free integer quarter-root Hasse barrier**:
   Using the exact polynomial identity
   `16*q*(q+1)^2 - (q^2 + 6*q + 1 - p^2)^2 = (4*p - (q - p - 1)^2) * ((q - 1)^2 + p^2 + 2*p*(q + 1))`,
   proves that `n < q^2 + 6*q + 1 ∧ 16*q*(q+1)^2 < (q^2 + 6*q + 1 - n)^2` implies `N < q`
   (and hence `¬(q ∣ N)` for `N > 0`) for every `p` with `p^2 ≤ n` and every `N` in the Hasse
   interval `(N - (p + 1))^2 ≤ 4*p`.
2. **Exact order-divisibility lemma**:
   For any prime `q`, `q ∣ m`, and element `P` of an additive group with `m • P = 0` and
   `(m / q) • P ≠ 0`, proves `q ∣ addOrderOf P` and (in a finite group `G`) `q ∣ Fintype.card G`.
3. **Goldwasser-Kilian single-step primality soundness (`goldwasser_kilian_prime`)**:
   If `n > 1`, `q` is prime satisfying the integer quarter-root threshold, `q ∣ m`, and for every
   prime `p ∣ n` there exists a finite additive group `G_p` whose cardinality lies in the Hasse
   interval for `p` and an element `P : G_p` with `m • P = 0` and `(m / q) • P ≠ 0`, then
   `Nat.Prime n`.
4. **Short Weierstrass discriminant-unit descent (`ZMod n → ZMod p`)**:
   If `p ∣ n` and `IsUnit (4*a^3 + 27*b^2 : ZMod n)`, then the reduced curve `y^2 = x^3 + a*x + b`
   over `ZMod p` has nonzero discriminant (invertible in `ZMod p`), and for any prime `p ∣ n`
   with `p > 3` (`(2 : ZMod p) ≠ 0`, `(3 : ZMod p) ≠ 0`), `WeierstrassCurve.Δ ≠ 0` so every point
   on the reduced curve is nonsingular.
5. **Recursive multi-step ECPP certificate-chain soundness (`ECPPChain.prime`)**:
   Inductively proves `Nat.Prime n` from any finite ECPP downrun certificate chain terminating in
   a verified base prime.

Scope: elliptic-curve primality certification soundness; no sub-sqrt ECDLP claim is made.
-/

namespace ECDLP.ECPP

/-! ## Section 1: Exact Square-Root-Free Integer Quarter-Root Hasse Barrier -/

/-- Integer Hasse interval predicate `|N - (p + 1)| ≤ 2 √p`, written without square roots. -/
def hasseBound (p N : ℕ) : Prop :=
  ((N : ℤ) - ((p : ℤ) + 1)) ^ 2 ≤ 4 * (p : ℤ)

/-- Exact square-root-free integer equivalent of Goldwasser-Kilian's `q > (n^{1/4} + 1)^2`
condition: `n < q^2 + 6*q + 1` and `16 * q * (q + 1)^2 < (q^2 + 6*q + 1 - n)^2`. -/
def gkQuarterRootCond (n q : ℕ) : Prop :=
  n < q ^ 2 + 6 * q + 1 ∧
    16 * q * (q + 1) ^ 2 < (q ^ 2 + 6 * q + 1 - n) ^ 2

/-- Core algebraic factorization linking the quarter-root polynomial condition to the
quadratic Hasse inequality. -/
theorem gk_polynomial_identity (P Q : ℤ) :
    16 * Q * (Q + 1) ^ 2 - (Q ^ 2 + 6 * Q + 1 - P ^ 2) ^ 2 =
      (4 * P - (Q - P - 1) ^ 2) * ((Q - 1) ^ 2 + P ^ 2 + 2 * P * (Q + 1)) := by
  ring

/-- Helper casting `gkQuarterRootCond n q` cleanly to `ℤ`. -/
private lemma gkQuarterRootCond_int {n q : ℕ} (hgk : gkQuarterRootCond n q) :
    (n : ℤ) < (q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 ∧
      16 * (q : ℤ) * ((q : ℤ) + 1) ^ 2 <
        ((q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (n : ℤ)) ^ 2 := by
  rcases hgk with ⟨hlt, hsq⟩
  have hltZ : (n : ℤ) < (q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 := by exact_mod_cast hlt
  have hsub : ((q ^ 2 + 6 * q + 1 - n : ℕ) : ℤ) =
      (q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (n : ℤ) := by
    rw [Nat.cast_sub hlt.le]
    push_cast
    ring
  have hcast : ((16 * q * (q + 1) ^ 2 : ℕ) : ℤ) <
      (((q ^ 2 + 6 * q + 1 - n) ^ 2 : ℕ) : ℤ) := by exact_mod_cast hsq
  rw [Nat.cast_pow, hsub] at hcast
  push_cast at hcast
  exact ⟨hltZ, hcast⟩

/-- Under `gkQuarterRootCond n q` (with `q ≥ 1`), any `p` with `p^2 ≤ n` satisfies `p + 1 < q`. -/
theorem lt_of_gkQuarterRootCond {n q p : ℕ} (hq : 1 ≤ q)
    (hgk : gkQuarterRootCond n q) (hp : p ^ 2 ≤ n) :
    p + 1 < q := by
  rcases gkQuarterRootCond_int hgk with ⟨hltZ, hsqZ⟩
  by_contra hge
  push Not at hge
  have hQ : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hPge : (q : ℤ) - 1 ≤ (p : ℤ) := by omega
  have hPsq : ((q : ℤ) - 1) ^ 2 ≤ (p : ℤ) ^ 2 := by nlinarith
  have hPn : (p : ℤ) ^ 2 ≤ (n : ℤ) := by exact_mod_cast hp
  have hdiff_le : (q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (n : ℤ) ≤ 8 * (q : ℤ) := by nlinarith
  have hdiff_pos : 0 < (q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (n : ℤ) := by linarith
  have hsq_le : ((q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (n : ℤ)) ^ 2 ≤ (8 * (q : ℤ)) ^ 2 := by
    nlinarith
  have h64 : (8 * (q : ℤ)) ^ 2 ≤ 16 * (q : ℤ) * ((q : ℤ) + 1) ^ 2 := by
    have hident : 16 * (q : ℤ) * ((q : ℤ) + 1) ^ 2 - (8 * (q : ℤ)) ^ 2 =
        16 * (q : ℤ) * ((q : ℤ) - 1) ^ 2 := by ring
    have hnn : 0 ≤ 16 * (q : ℤ) * ((q : ℤ) - 1) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  linarith

/-- Exact integer quarter-root Hasse barrier: under `gkQuarterRootCond n q` (with `q ≥ 1`),
every `p` with `p^2 ≤ n` and every `N` in the Hasse interval `(N - (p + 1))^2 ≤ 4*p`
strictly satisfies `N < q`. -/
theorem hasse_lt_of_gkQuarterRootCond {n q p N : ℕ} (hq : 1 ≤ q)
    (hgk : gkQuarterRootCond n q) (hp : p ^ 2 ≤ n) (hH : hasseBound p N) :
    N < q := by
  have hp1 : p + 1 < q := lt_of_gkQuarterRootCond hq hgk hp
  rcases gkQuarterRootCond_int hgk with ⟨hltZ, hsqZ⟩
  by_contra hge
  push Not at hge
  have hQ : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hP : (0 : ℤ) ≤ (p : ℤ) := by positivity
  have hPn : (p : ℤ) ^ 2 ≤ (n : ℤ) := by exact_mod_cast hp
  have hQp : (0 : ℤ) < (q : ℤ) - (p : ℤ) - 1 := by omega
  have hNq : (q : ℤ) - (p : ℤ) - 1 ≤ (N : ℤ) - ((p : ℤ) + 1) := by omega
  have hQhasse : ((q : ℤ) - (p : ℤ) - 1) ^ 2 ≤ 4 * (p : ℤ) := by
    have h1 : ((q : ℤ) - (p : ℤ) - 1) ^ 2 ≤ ((N : ℤ) - ((p : ℤ) + 1)) ^ 2 := by nlinarith
    exact h1.trans hH
  have hfac1 : 0 ≤ 4 * (p : ℤ) - ((q : ℤ) - (p : ℤ) - 1) ^ 2 := by linarith
  have hfac2 : 0 ≤ ((q : ℤ) - 1) ^ 2 + (p : ℤ) ^ 2 + 2 * (p : ℤ) * ((q : ℤ) + 1) :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (by linarith) (by linarith))
  have hprod : 0 ≤ 16 * (q : ℤ) * ((q : ℤ) + 1) ^ 2 -
      ((q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (p : ℤ) ^ 2) ^ 2 := by
    rw [gk_polynomial_identity (p : ℤ) (q : ℤ)]
    exact mul_nonneg hfac1 hfac2
  have ha : 0 ≤ (q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (n : ℤ) := by linarith
  have hb : (q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (n : ℤ) ≤
      (q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (p : ℤ) ^ 2 := by linarith
  have hmono : ((q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (n : ℤ)) ^ 2 ≤
      ((q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (p : ℤ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ ha hb 2
  linarith

/-- Corollary: a positive integer `N` in the Hasse interval for `p` (`p^2 ≤ n`) cannot be
divisible by `q` when `gkQuarterRootCond n q` holds. -/
theorem not_dvd_of_gkQuarterRootCond {n q p N : ℕ} (hq : 1 ≤ q) (hN : 0 < N)
    (hgk : gkQuarterRootCond n q) (hp : p ^ 2 ≤ n) (hH : hasseBound p N) :
    ¬ (q ∣ N) := by
  intro hdvd
  have hle : q ≤ N := Nat.le_of_dvd hN hdvd
  have hlt : N < q := hasse_lt_of_gkQuarterRootCond hq hgk hp hH
  omega

/-- Convenient sufficient condition: an explicit fourth-root upper witness `s ≥ 1` with
`n < s^4` and `(s + 1)^2 ≤ q` yields `gkQuarterRootCond n q` directly. -/
theorem gkQuarterRootCond_of_fourth_root_bound {n q s : ℕ} (hs : 1 ≤ s)
    (hn : n < s ^ 4) (hq : (s + 1) ^ 2 ≤ q) :
    gkQuarterRootCond n q := by
  have hQ : ((s : ℤ) + 1) ^ 2 ≤ (q : ℤ) := by exact_mod_cast hq
  have hS : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have hN : (n : ℤ) < (s : ℤ) ^ 4 := by exact_mod_cast hn
  set r : ℤ := (q : ℤ) - ((s : ℤ) + 1) ^ 2 with hr_def
  have hr : 0 ≤ r := by linarith
  have hq_eq : (q : ℤ) = ((s : ℤ) + 1) ^ 2 + r := by linarith
  have hpos_s : 0 < (q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (s : ℤ) ^ 4 := by
    have hexp : (q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (s : ℤ) ^ 4 =
        r ^ 2 + 2 * r * ((s : ℤ) ^ 2 + 2 * (s : ℤ) + 4) +
          4 * (s : ℤ) ^ 3 + 12 * (s : ℤ) ^ 2 + 16 * (s : ℤ) + 8 := by
      rw [hq_eq]; ring
    rw [hexp]
    have h1 : 0 ≤ r ^ 2 := sq_nonneg r
    have h2 : 0 ≤ 2 * r * ((s : ℤ) ^ 2 + 2 * (s : ℤ) + 4) :=
      mul_nonneg (by linarith) (by nlinarith)
    have h3 : 0 < 4 * (s : ℤ) ^ 3 + 12 * (s : ℤ) ^ 2 + 16 * (s : ℤ) + 8 := by
      have hs3 : (1 : ℤ) ≤ (s : ℤ) ^ 3 := one_le_pow₀ hS
      have hs2 : (1 : ℤ) ≤ (s : ℤ) ^ 2 := one_le_pow₀ hS
      linarith
    linarith
  have hltZ : (n : ℤ) < (q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 := by linarith
  have hlt : n < q ^ 2 + 6 * q + 1 := by exact_mod_cast hltZ
  refine ⟨hlt, ?_⟩
  have hsub : ((q ^ 2 + 6 * q + 1 - n : ℕ) : ℤ) =
      (q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (n : ℤ) := by
    rw [Nat.cast_sub hlt.le]; push_cast; ring
  have hstep : 16 * (q : ℤ) * ((q : ℤ) + 1) ^ 2 ≤
      ((q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (s : ℤ) ^ 4) ^ 2 := by
    have hid := gk_polynomial_identity ((s : ℤ) ^ 2) (q : ℤ)
    have hsq4 : ((s : ℤ) ^ 2) ^ 2 = (s : ℤ) ^ 4 := by ring
    rw [hsq4] at hid
    have h2 : 4 * (s : ℤ) ^ 2 - ((q : ℤ) - (s : ℤ) ^ 2 - 1) ^ 2 = -(4 * (s : ℤ) * r + r ^ 2) := by
      rw [hq_eq]; ring
    have hq_ge1 : (1 : ℤ) ≤ (q : ℤ) := by nlinarith
    have h3 : 0 ≤ ((q : ℤ) - 1) ^ 2 + (s : ℤ) ^ 4 +
        2 * (s : ℤ) ^ 2 * ((q : ℤ) + 1) := by
      rw [← hsq4]
      exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith))
    have hneg : -(4 * (s : ℤ) * r + r ^ 2) ≤ 0 := by
      have : 0 ≤ 4 * (s : ℤ) * r + r ^ 2 :=
        add_nonneg (mul_nonneg (by linarith) hr) (sq_nonneg r)
      linarith
    have hle0 : 16 * (q : ℤ) * ((q : ℤ) + 1) ^ 2 -
        ((q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (s : ℤ) ^ 4) ^ 2 ≤ 0 := by
      rw [hid, h2]
      exact mul_nonpos_of_nonpos_of_nonneg hneg h3
    linarith
  have hlow : (q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (s : ℤ) ^ 4 <
      (q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (n : ℤ) := by linarith
  have hstrict_sq : ((q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (s : ℤ) ^ 4) ^ 2 <
      ((q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (n : ℤ)) ^ 2 :=
    pow_lt_pow_left₀ hlow hpos_s.le (by decide)
  have hstrict : 16 * (q : ℤ) * ((q : ℤ) + 1) ^ 2 <
      ((q : ℤ) ^ 2 + 6 * (q : ℤ) + 1 - (n : ℤ)) ^ 2 :=
    lt_of_le_of_lt hstep hstrict_sq
  have hcast : ((16 * q * (q + 1) ^ 2 : ℕ) : ℤ) <
      (((q ^ 2 + 6 * q + 1 - n) ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_pow, hsub]
    push_cast
    exact hstrict
  exact_mod_cast hcast

/-! ## Section 2: Order-Divisibility & Goldwasser-Kilian Single-Step Soundness -/

/-- If `q` is prime, `q ∣ m`, `m • P = 0`, and `(m / q) • P ≠ 0` in an additive group `G`,
then `q ∣ addOrderOf P`. -/
theorem prime_dvd_addOrderOf_of_nsmul_eq_zero {G : Type*} [AddGroup G]
    {m q : ℕ} (hq : Nat.Prime q) (hdvd : q ∣ m) {P : G}
    (hm : m • P = 0) (hmq : (m / q) • P ≠ 0) :
    q ∣ addOrderOf P := by
  have hord_dvd_m : addOrderOf P ∣ m := addOrderOf_dvd_of_nsmul_eq_zero hm
  have hnot_dvd : ¬ (addOrderOf P ∣ m / q) := by
    intro h
    exact hmq (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  rcases hdvd with ⟨k, rfl⟩
  have hdiv : q * k / q = k := Nat.mul_div_cancel_left k hq.pos
  rw [hdiv] at hnot_dvd
  -- Since addOrderOf P ∣ q * k and ¬(addOrderOf P ∣ k), q must divide addOrderOf P.
  by_contra hq_not
  have hcop : Nat.Coprime q (addOrderOf P) := hq.coprime_iff_not_dvd.mpr hq_not
  have hdvd_k : addOrderOf P ∣ k := hcop.symm.dvd_of_dvd_mul_left hord_dvd_m
  exact hnot_dvd hdvd_k

/-- In a finite additive group `G`, an element witnessing `m • P = 0` and `(m / q) • P ≠ 0`
for prime `q ∣ m` forces `q ∣ Fintype.card G`. -/
theorem prime_dvd_card_of_nsmul_witness {G : Type*} [AddGroup G] [Fintype G]
    {m q : ℕ} (hq : Nat.Prime q) (hdvd : q ∣ m) {P : G}
    (hm : m • P = 0) (hmq : (m / q) • P ≠ 0) :
    q ∣ Fintype.card G :=
  (prime_dvd_addOrderOf_of_nsmul_eq_zero hq hdvd hm hmq).trans addOrderOf_dvd_card

/-- **Goldwasser-Kilian (1986) Single-Step ECPP Primality Soundness Theorem**:
If `n > 1`, `q` is a prime satisfying the exact integer quarter-root condition
`gkQuarterRootCond n q`, `q ∣ m`, and for every prime divisor `p ∣ n` there exists a finite
additive group `G_p` with `hasseBound p (Fintype.card G_p)` and an element `P : G_p` satisfying
`m • P = 0` and `(m / q) • P ≠ 0`, then `Nat.Prime n`. -/
theorem goldwasser_kilian_prime {n m q : ℕ} (hn : 1 < n) (hq : Nat.Prime q)
    (hgk : gkQuarterRootCond n q) (hdvd : q ∣ m)
    (hgroup : ∀ p : ℕ, Nat.Prime p → p ∣ n →
      ∃ (G : Type) (_ : AddGroup G) (_ : Fintype G) (P : G),
        hasseBound p (Fintype.card G) ∧ m • P = 0 ∧ (m / q) • P ≠ 0) :
    Nat.Prime n := by
  by_contra hnot
  -- Every composite n > 1 has a prime factor p with p^2 ≤ n.
  have hmin_prime : Nat.Prime (Nat.minFac n) := Nat.minFac_prime (by omega)
  have hmin_dvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have hmin_sq : (Nat.minFac n) ^ 2 ≤ n := by
    have h := Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    simpa [sq] using h
  obtain ⟨G, hAG, hFT, P, hHasse, hm, hmq⟩ := hgroup (Nat.minFac n) hmin_prime hmin_dvd
  have hq_dvd_card : q ∣ @Fintype.card G hFT :=
    @prime_dvd_card_of_nsmul_witness G hAG hFT m q hq hdvd P hm hmq
  have hcard_pos : 0 < @Fintype.card G hFT :=
    @Fintype.card_pos G hFT ⟨P⟩
  have hnot_dvd : ¬ (q ∣ @Fintype.card G hFT) :=
    not_dvd_of_gkQuarterRootCond hq.one_le hcard_pos hgk hmin_sq hHasse
  exact hnot_dvd hq_dvd_card

/-! ## Section 3: Short Weierstrass Discriminant-Unit Descent (`ZMod n → ZMod p`) -/

/-- Short Weierstrass curve `y^2 = x^3 + a*x + b` over a commutative ring `R`. -/
def shortCurve (R : Type*) [CommRing R] (a b : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, a, b⟩

/-- Discriminant formula for a short Weierstrass curve `y^2 = x^3 + a*x + b`:
`Δ = -16 * (4 * a^3 + 27 * b^2)`. -/
theorem shortCurve_discr {R : Type*} [CommRing R] (a b : R) :
    (shortCurve R a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Ring homomorphism reduction `ZMod n →+* ZMod p` preserves units of `4*a^3 + 27*b^2`:
if `p ∣ n` and `IsUnit (4*a^3 + 27*b^2 : ZMod n)`, then the reduced discriminant factor
is a unit (hence nonzero for prime `p`) in `ZMod p`. -/
theorem shortCurve_discr_unit_descent {n p : ℕ} (hdvd : p ∣ n) (a b : ZMod n)
    (hu : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    let f := ZMod.castHom hdvd (ZMod p)
    IsUnit (4 * f a ^ 3 + 27 * f b ^ 2) := by
  intro f
  have hmap : f (4 * a ^ 3 + 27 * b ^ 2) = 4 * f a ^ 3 + 27 * f b ^ 2 := by
    simp [map_add, map_mul, map_pow, map_ofNat]
  rw [← hmap]
  exact hu.map f

/-- When `p` is an odd prime (`p ≠ 2`) dividing `n` and `4*a^3 + 27*b^2` is a unit in `ZMod n`,
the reduced short Weierstrass curve over `ZMod p` has nonzero discriminant `Δ ≠ 0`
(equivalently, is an elliptic curve over `ZMod p`). -/
theorem shortCurve_discr_ne_zero_descent {n p : ℕ} [Fact (Nat.Prime p)]
    (hp2 : p ≠ 2) (hdvd : p ∣ n) (a b : ZMod n)
    (hu : IsUnit (4 * a ^ 3 + 27 * b ^ 2)) :
    let f := ZMod.castHom hdvd (ZMod p)
    (shortCurve (ZMod p) (f a) (f b)).Δ ≠ 0 := by
  intro f
  rw [shortCurve_discr]
  have hunit : IsUnit (4 * f a ^ 3 + 27 * f b ^ 2) :=
    shortCurve_discr_unit_descent hdvd a b hu
  have hnz : (4 * f a ^ 3 + 27 * f b ^ 2 : ZMod p) ≠ 0 := hunit.ne_zero
  have h16 : (-16 : ZMod p) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
      have hge : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
      omega
    have hpow : (2 : ZMod p) ^ 4 ≠ 0 := pow_ne_zero 4 h2
    have heq : (-16 : ZMod p) = -((2 : ZMod p) ^ 4) := by norm_num
    rw [heq]
    exact neg_ne_zero.mpr hpow
  exact mul_ne_zero h16 hnz

/-- Projective Z-coordinate invertibility descent: if `p ∣ n` and `IsUnit (z : ZMod n)`
(equivalently `Nat.Coprime z.val n`), then `ZMod.castHom hdvd (ZMod p) z ≠ 0` in `ZMod p`,
ensuring an affine/projective certificate point `[m/q]P` cannot collapse to infinity mod `p`. -/
theorem unit_z_ne_zero_mod_prime {n p : ℕ} [Fact (Nat.Prime p)]
    (hdvd : p ∣ n) (z : ZMod n) (hu : IsUnit z) :
    ZMod.castHom hdvd (ZMod p) z ≠ 0 :=
  (hu.map (ZMod.castHom hdvd (ZMod p))).ne_zero

/-! ## Section 4: Recursive Multi-Step ECPP Certificate-Chain Soundness -/

/-- Recursive Goldwasser-Kilian ECPP downrun certificate chain proving primality of `n`:
- `base`: terminates at a directly verified base prime `n`.
- `step`: reduces primality of `n` (`1 < n`) to primality of a smaller prime `q` via an ECPP
  step witness (`gkQuarterRootCond n q`, `q ∣ m`, and Hasse-bounded group order witness at every
  prime divisor `p ∣ n`). -/
inductive ECPPChain : ℕ → Prop
  | base {n : ℕ} (hprime : Nat.Prime n) : ECPPChain n
  | step {n m q : ℕ}
      (hn : 1 < n)
      (hgk : gkQuarterRootCond n q)
      (hdvd : q ∣ m)
      (hgroup : ∀ p : ℕ, Nat.Prime p → p ∣ n →
        ∃ (G : Type) (_ : AddGroup G) (_ : Fintype G) (P : G),
          hasseBound p (Fintype.card G) ∧ m • P = 0 ∧ (m / q) • P ≠ 0)
      (hnext : ECPPChain q) :
      ECPPChain n

/-- **Multi-Step ECPP Certificate-Chain Soundness Theorem**:
Any integer `n` possessing a valid recursive `ECPPChain` is prime. -/
theorem ECPPChain.prime {n : ℕ} (hc : ECPPChain n) : Nat.Prime n := by
  induction hc with
  | base hprime => exact hprime
  | step hn hgk hdvd hgroup _ ih =>
    exact goldwasser_kilian_prime hn ih hgk hdvd hgroup

end ECDLP.ECPP
