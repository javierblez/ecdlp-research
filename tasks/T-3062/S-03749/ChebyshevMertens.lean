import Mathlib

/-!
# Chebyshev's Prime Counting Theorem (1850) & Mertens' First Theorem (1874)

A 100%-from-scratch formalization in Lean 4 + Mathlib establishing explicit,
unconditional non-asymptotic bounds across all integers:

1. **Legendre's Factorial Valuation Formula (1808)**:
   For every prime `p` and `n : ℕ`,
   `padicValNat p (n!) = ∑ k ∈ Icc 1 n, n / p^k = ∑ k ∈ Icc 1 (Nat.log p n), n / p^k`.
2. **Erdős's Primorial Binomial Divisibility & Chebyshev's Theta Upper Bound**:
   `∏_{m+1 < p ≤ 2m+1} p ∣ C(2m+1, m) ≤ 4^m`, yielding by strong induction
   `θ(n) = ∑_{p ≤ n} log p ≤ (2 log 2) n` for ALL `n : ℕ`.
3. **Chebyshev's Upper Bound on `π(n)`**:
   For ALL `n ≥ 2`, `π(n) ≤ (4 log 2 + 2) * (n / log n)`.
4. **Central Binomial Valuation Bound & Chebyshev's Lower Bound on `ψ(n)` and `π(n)`**:
   `2^m ≤ C(2m, m)` and `padicValNat p (C(2m, m)) ≤ Nat.log p (2m)`, yielding
   `m log 2 ≤ ψ(2m) ≤ π(2m) log(2m)` and `(log 2 / 3) * (n / log n) ≤ π(n)` for ALL `n ≥ 2`.
5. **Dyadic Prime Tail Convergence & Mertens' First Theorem (1874)**:
   Using dyadic summation with our `θ(2^(j+1))` bound,
   `∑_{p ≤ n} (log p) / (p (p - 1)) ≤ 8 log 2`, and combining with Legendre's formula
   and `n log n - n ≤ log(n!) ≤ n log n` yields for EVERY `n ≥ 1`:
   `log n - (1 + 8 log 2) ≤ ∑_{p ≤ n} (log p) / p ≤ log n + 2 log 2`,
   hence `|∑_{p ≤ n} (log p) / p - log n| ≤ 1 + 8 log 2`.
-/

namespace ChebyshevMertens

open Real Finset Nat
open scoped BigOperators

/-! ## Section 1: Legendre's Factorial Valuation Formula (1808) -/

/-- Auxiliary: for a prime `p` and `n : ℕ`, `n + 1 < p ^ (n + 1)`. -/
lemma lt_prime_pow_succ {p : ℕ} (hp : p.Prime) (n : ℕ) : n + 1 < p ^ (n + 1) := by
  have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (n + 1) ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp.two_le (n + 1)
  omega

/-- Auxiliary: for a prime `p` and `n : ℕ`, the number of `k ∈ Icc 1 n` with `p^k ∣ n + 1`
    equals `(n + 1).factorization p`. -/
lemma card_dvd_Icc_eq_factorization {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ((Finset.Icc 1 n).filter (fun k => p ^ k ∣ n + 1)).card = (n + 1).factorization p := by
  have hle : (n + 1).factorization p ≤ n := by
    by_contra hgt
    push Not at hgt
    have hdvd : p ^ ((n + 1).factorization p) ∣ n + 1 := Nat.ordProj_dvd (n + 1) p
    have h1 : p ^ (n + 1) ≤ p ^ ((n + 1).factorization p) :=
      Nat.pow_le_pow_right hp.pos hgt
    have h2 : p ^ ((n + 1).factorization p) ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
    have h3 : n + 1 < p ^ (n + 1) := lt_prime_pow_succ hp n
    omega
  have hset : (Finset.Icc 1 n).filter (fun k => p ^ k ∣ n + 1) =
      Finset.Icc 1 ((n + 1).factorization p) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, le_trans h2 hle⟩, h2⟩
  rw [hset, Nat.card_Icc]
  omega

/-- **Legendre's Formula (1808)**:
    For every prime `p` and `n : ℕ`, `n.factorial.factorization p = ∑ k ∈ Icc 1 n, n / p^k`. -/
theorem legendre_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n.factorial.factorization p = ∑ k ∈ Finset.Icc 1 n, n / p ^ k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m),
      Finsupp.add_apply, ih]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have htop : (m + 1) / p ^ (m + 1) = 0 := Nat.div_eq_of_lt (lt_prime_pow_succ hp m)
    rw [htop, zero_add]
    have hstep : ∑ k ∈ Finset.Icc 1 m, (m + 1) / p ^ k =
        ∑ k ∈ Finset.Icc 1 m, (m / p ^ k + if p ^ k ∣ m + 1 then 1 else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Nat.succ_div
    rw [hstep, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id,
      card_dvd_Icc_eq_factorization hp m]
    ring

/-- Truncated Legendre's Formula up to `N` whenever `n < p ^ (N + 1)` (in particular `N = Nat.log p n`). -/
theorem legendre_factorial_upto {p : ℕ} (hp : p.Prime) {n N : ℕ} (hN : n < p ^ (N + 1)) :
    n.factorial.factorization p = ∑ k ∈ Finset.Icc 1 N, n / p ^ k := by
  rw [legendre_factorial hp n]
  let M := max n N
  have h1 : ∑ k ∈ Finset.Icc 1 n, n / p ^ k = ∑ k ∈ Finset.Icc 1 M, n / p ^ k := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left n N)) fun k hk hkn => ?_
    simp only [Finset.mem_Icc] at hk hkn
    have hgt : n < k := by omega
    have hlt : n < p ^ k := by
      have h2 : n < 2 ^ k := lt_of_lt_of_le hgt (le_of_lt Nat.lt_two_pow_self)
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_left hp.two_le k)
    exact Nat.div_eq_of_lt hlt
  have h2 : ∑ k ∈ Finset.Icc 1 N, n / p ^ k = ∑ k ∈ Finset.Icc 1 M, n / p ^ k := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right n N)) fun k hk hkN => ?_
    simp only [Finset.mem_Icc] at hk hkN
    have hge : N + 1 ≤ k := by omega
    have hlt : n < p ^ k := lt_of_lt_of_le hN (Nat.pow_le_pow_right hp.pos hge)
    exact Nat.div_eq_of_lt hlt
  rw [h1, h2]

/-- Logarithmic Fundamental Theorem of Arithmetic:
    if `m ≥ 1` and every prime factor of `m` is `≤ N`, then
    `log m = ∑_{p ≤ N, p prime} m.factorization p * log p`. -/
theorem log_eq_sum_factorization {m N : ℕ} (hm : m ≠ 0)
    (hbound : ∀ p ∈ m.primeFactors, p ≤ N) :
    Real.log (m : ℝ) =
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : (∏ p ∈ m.primeFactors, p ^ (m.factorization p)) = m := by
    clear hbound
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm1 : m = 1
      · subst hm1; simp
      · have hm2 : 2 ≤ m := by omega
        let q := m.minFac
        have hq_pr : q.Prime := Nat.minFac_prime (by omega)
        have hq_dvd : q ∣ m := Nat.minFac_dvd m
        let k := m.factorization q
        have hk_pos : 1 ≤ k := by
          have h1 : q ^ 1 ∣ m := by simpa using hq_dvd
          exact (hq_pr.pow_dvd_iff_le_factorization hm).mp h1
        have hqk_dvd : q ^ k ∣ m := Nat.ordProj_dvd m q
        obtain ⟨r, hr_eq⟩ := hqk_dvd
        have hr_ne : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr_eq; exact hm hr_eq
        have hqk_gt1 : 1 < q ^ k := by
          have hq2 : 2 ≤ q := hq_pr.two_le
          have : 2 ^ 1 ≤ q ^ k := le_trans (Nat.pow_le_pow_right (by norm_num) hk_pos) (Nat.pow_le_pow_left hq2 k)
          omega
        have hr_lt : r < m := by
          have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_ne
          nlinarith
        have hndvd_r : ¬ q ∣ r := by
          intro hqr
          obtain ⟨t, ht⟩ := hqr
          have hdvd_succ : q ^ (k + 1) ∣ m := by
            refine ⟨t, ?_⟩
            rw [hr_eq, ht, pow_succ]; ring
          have hle := (hq_pr.pow_dvd_iff_le_factorization hm).mp hdvd_succ
          omega
        have hpf_eq : m.primeFactors = insert q r.primeFactors := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_insert]
          constructor
          · rintro ⟨hp, hpm, _⟩
            rw [hr_eq] at hpm
            rcases hp.dvd_mul.mp hpm with h1 | h2
            · left; exact (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp (hp.dvd_of_dvd_pow h1)
            · right; exact ⟨hp, h2, hr_ne⟩
          · rintro (rfl | ⟨hp, hpr, _⟩)
            · exact ⟨hq_pr, hq_dvd, hm⟩
            · exact ⟨hp, hr_eq ▸ dvd_mul_of_dvd_right hpr _, hm⟩
        have hq_notmem : q ∉ r.primeFactors := fun h => hndvd_r (Nat.dvd_of_mem_primeFactors h)
        have hfac_split : ∀ p ∈ r.primeFactors, m.factorization p = r.factorization p := by
          intro p hp
          have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hpq : p ≠ q := fun h => hq_notmem (h ▸ hp)
          have hqk_ne : q ^ k ≠ 0 := pow_ne_zero k hq_pr.ne_zero
          rw [hr_eq, Nat.factorization_mul hqk_ne hr_ne, Finsupp.add_apply]
          have hnd : ¬ p ∣ q ^ k := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp (hp_pr.dvd_of_dvd_pow h))
          rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]
        rw [hpf_eq, Finset.prod_insert hq_notmem]
        have hprod_r : ∏ p ∈ r.primeFactors, p ^ m.factorization p = r := by
          rw [Finset.prod_congr rfl fun p hp => by rw [hfac_split p hp]]
          exact ih r hr_lt hr_ne
        rw [hprod_r, ← hr_eq]
  have hprodR : (m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p)) := by
    have h : ((∏ p ∈ m.primeFactors, p ^ (m.factorization p) : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast hprod
    rw [← h, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
  rw [hprodR, Real.log_prod]
  · have hrewrite : ∑ p ∈ m.primeFactors, Real.log ((p : ℝ) ^ m.factorization p) =
        ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) (m.factorization p)
    rw [hrewrite]
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact ⟨⟨hprime.one_le, hbound p hp⟩, hprime⟩
    · intro p hp hnot
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      have hndvd : ¬ p ∣ m := by
        intro hdvd
        exact hnot (Nat.mem_primeFactors.mpr ⟨hp.2, hdvd, hm⟩)
      have hval0 : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
      simp [hval0]
  · intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
    exact pow_ne_zero _ hp0

/-! ## Section 2: Chebyshev's Theta Function `θ(n)` and Upper Bound `θ(n) ≤ (2 log 2) n` -/

/-- The finset of all primes `p ≤ n`. -/
def primesUpTo (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter Nat.Prime

/-- Chebyshev's first function `θ(n) = ∑_{p ≤ n} log p`. -/
noncomputable def chebyshevTheta (n : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo n, Real.log (p : ℝ)

/-- Prime counting function `π(n) = #{p ≤ n : p prime}`. -/
def primePi (n : ℕ) : ℕ := (primesUpTo n).card

/-- Chebyshev's second function `ψ(n) = ∑_{p ≤ n} ⌊log_p n⌋ * log p`. -/
noncomputable def chebyshevPsi (n : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo n, (Nat.log p n : ℝ) * Real.log (p : ℝ)

/-- Auxiliary: a finset of distinct primes that each divide `N` has product dividing `N`. -/
private lemma prod_primes_dvd {S : Finset ℕ} {N : ℕ}
    (hpr : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ N) :
    (∏ p ∈ S, p) ∣ N := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
    have ha_dvd : a ∣ N := hdvd a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ p ∈ s, p) ∣ N := ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
      (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      rw [ha_pr.coprime_iff_not_dvd]
      intro hdiv
      have hex_dvd : ∀ t : Finset ℕ, a ∣ ∏ p ∈ t, p → ∃ p ∈ t, a ∣ p := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          intro h1
          simp only [Finset.prod_empty] at h1
          exact absurd (Nat.dvd_one.mp h1) ha_pr.ne_one
        | @insert b u hb ihu =>
          intro hmul
          rw [Finset.prod_insert hb] at hmul
          rcases ha_pr.dvd_mul.mp hmul with h1 | h2
          · exact ⟨b, Finset.mem_insert_self b u, h1⟩
          · obtain ⟨p, hpu, hap⟩ := ihu h2
            exact ⟨p, Finset.mem_insert_of_mem hpu, hap⟩
      obtain ⟨p, hps, hap⟩ := hex_dvd s hdiv
      have hp_pr : p.Prime := hpr p (Finset.mem_insert_of_mem hps)
      have heq : a = p := (Nat.prime_dvd_prime_iff_eq ha_pr hp_pr).mp hap
      exact ha (heq ▸ hps)
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

/-- **Erdős's Primorial Binomial Divisibility**:
    `∏_{m+1 < p ≤ 2m+1} p ∣ C(2m+1, m)`. -/
theorem primorial_dvd_choose_odd (m : ℕ) :
    (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ∣ (2 * m + 1).choose m := by
  refine prod_primes_dvd (fun p hp => (Finset.mem_filter.mp hp).2) fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨hgt, hle⟩, hprime⟩ := hp
  have hid := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
  have hsub : 2 * m + 1 - m = m + 1 := by omega
  rw [hsub] at hid
  have hdvd_fac : p ∣ (2 * m + 1).factorial := hprime.dvd_factorial.mpr hle
  rw [← hid] at hdvd_fac
  have hndvd1 : ¬ p ∣ m.factorial := by
    rw [hprime.dvd_factorial]; omega
  have hndvd2 : ¬ p ∣ (m + 1).factorial := by
    rw [hprime.dvd_factorial]; omega
  have h1 : p ∣ (2 * m + 1).choose m * m.factorial :=
    (hprime.dvd_mul.mp hdvd_fac).resolve_right hndvd2
  exact (hprime.dvd_mul.mp h1).resolve_right hndvd1

/-- Elementary binomial upper bound `C(2m+1, m) ≤ 4^m`. -/
lemma choose_odd_le_four_pow (m : ℕ) : (2 * m + 1).choose m ≤ 4 ^ m := by
  have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    have h := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rwa [hsub] at h
  have hsum : ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k = 2 ^ (2 * m + 1) :=
    Nat.sum_range_choose (2 * m + 1)
  have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hk ⊢
    omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => (2 * m + 1).choose k)
    hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (by omega : m ≠ m + 1), hsymm, hsum] at hle
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul]; norm_num; ring
  omega

/-- Odd dyadic increment bound: `θ(2m + 1) - θ(m + 1) ≤ (2m) log 2`. -/
lemma chebyshevTheta_odd_step (m : ℕ) :
    chebyshevTheta (2 * m + 1) - chebyshevTheta (m + 1) ≤ (2 * (m : ℝ)) * Real.log 2 := by
  have hsplit : primesUpTo (2 * m + 1) =
      primesUpTo (m + 1) ∪ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime := by
    ext p
    simp only [primesUpTo, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ m + 1
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, by omega⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hdisj : Disjoint (primesUpTo (m + 1)) ((Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
    omega
  have hdiff : chebyshevTheta (2 * m + 1) - chebyshevTheta (m + 1) =
      ∑ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
    unfold chebyshevTheta
    rw [hsplit, Finset.sum_union hdisj]
    ring
  rw [hdiff]
  let P : ℕ := ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p
  have hP_pos : 0 < P := by
    refine Finset.prod_pos fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    exact hp.2.pos
  have hlogP : ∑ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, Real.log (p : ℝ) =
      Real.log (P : ℝ) := by
    dsimp only [P]
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact Nat.cast_ne_zero.mpr hp.2.ne_zero
  rw [hlogP]
  have hdvd : P ∣ (2 * m + 1).choose m := primorial_dvd_choose_odd m
  have hchoose_pos : 0 < (2 * m + 1).choose m := Nat.choose_pos (by omega)
  have hP_le : P ≤ 4 ^ m := le_trans (Nat.le_of_dvd hchoose_pos hdvd) (choose_odd_le_four_pow m)
  have hP_leR : (P : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast hP_le
  have hlog_le : Real.log (P : ℝ) ≤ Real.log ((4 : ℝ) ^ m) :=
    Real.log_le_log (Nat.cast_pos.mpr hP_pos) hP_leR
  have hlog4 : Real.log ((4 : ℝ) ^ m) = (2 * (m : ℝ)) * Real.log 2 := by
    rw [Real.log_pow]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast; ring
  linarith

/-- **Chebyshev's Upper Bound on `θ(n)` (1850)**:
    For EVERY `n : ℕ`, `θ(n) ≤ (2 log 2) * n`. -/
theorem chebyshevTheta_le (n : ℕ) : chebyshevTheta n ≤ (2 * Real.log 2) * (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · simp [chebyshevTheta, primesUpTo]
    · have h1 : primesUpTo 1 = ∅ := by decide
      unfold chebyshevTheta; rw [h1]; simp; positivity
    · have h2 : primesUpTo 2 = {2} := by decide
      unfold chebyshevTheta; rw [h2]; simp
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    · -- n = k + 3 ≥ 3
      let N := k + 3
      by_cases heven : N % 2 = 0
      · -- Even N ≥ 4 is composite, so θ(N) = θ(N - 1)
        have hnotprime : ¬ N.Prime := by
          intro hp
          have h2dvd : 2 ∣ N := Nat.dvd_of_mod_eq_zero heven
          rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
        have hpeq : primesUpTo N = primesUpTo (N - 1) := by
          ext p
          simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            have hne : p ≠ N := fun heq => hnotprime (heq ▸ hp)
            exact ⟨⟨h1, by omega⟩, hp⟩
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        have hteq : chebyshevTheta N = chebyshevTheta (N - 1) := by
          unfold chebyshevTheta; rw [hpeq]
        have hprev := ih (N - 1) (by omega)
        have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
        have hleR : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N - 1 ≤ N)
        rw [hteq]
        nlinarith
      · -- Odd N = 2m + 1 with m ≥ 1
        let m := N / 2
        have hN_eq : N = 2 * m + 1 := by omega
        have hm1_lt : m + 1 < N := by omega
        have hstep := chebyshevTheta_odd_step m
        have hprev := ih (m + 1) hm1_lt
        change chebyshevTheta N ≤ (2 * Real.log 2) * (N : ℝ)
        rw [hN_eq]
        push_cast at hprev ⊢
        linarith

/-! ## Section 3: Chebyshev's Upper & Lower Bounds on `π(n)` (1850) -/

/-- **Chebyshev's Upper Bound on the Prime Counting Function**:
    For EVERY `n ≥ 2`, `π(n) ≤ (4 log 2 + 2) * (n / log n)`. -/
theorem chebyshev_pi_upper {n : ℕ} (hn : 2 ≤ n) :
    (primePi n : ℝ) ≤ (4 * Real.log 2 + 2) * ((n : ℝ) / Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let k := Nat.sqrt n
  have hk_le_n : k ≤ n := Nat.sqrt_le_self n
  have hk_sq_le : k * k ≤ n := Nat.sqrt_le n
  have hn_lt_succ_sq : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
  have hsplit : primesUpTo n = primesUpTo k ∪ (Finset.Ioc k n).filter Nat.Prime := by
    ext p
    simp only [primesUpTo, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ k
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, le_trans h2 hk_le_n⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hdisj : Disjoint (primesUpTo k) ((Finset.Ioc k n).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
    omega
  have hcard : primePi n = primePi k + ((Finset.Ioc k n).filter Nat.Prime).card := by
    unfold primePi; rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have htail_lb : (((Finset.Ioc k n).filter Nat.Prime).card : ℝ) * ((1 / 2) * Real.log (n : ℝ)) ≤
      chebyshevTheta n := by
    have hsum_ge : (((Finset.Ioc k n).filter Nat.Prime).card : ℝ) * ((1 / 2) * Real.log (n : ℝ)) ≤
        ∑ p ∈ (Finset.Ioc k n).filter Nat.Prime, Real.log (p : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      have hp_ge : k + 1 ≤ p := by omega
      have hsq : n < p * p := lt_of_lt_of_le hn_lt_succ_sq (Nat.mul_le_mul hp_ge hp_ge)
      have hsqR : (n : ℝ) < (p : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast hsq
      have hlog_lt := Real.log_lt_log hn_pos hsqR
      rw [Real.log_pow] at hlog_lt
      push_cast at hlog_lt
      linarith
    have hsub_le : ∑ p ∈ (Finset.Ioc k n).filter Nat.Prime, Real.log (p : ℝ) ≤ chebyshevTheta n := by
      unfold chebyshevTheta
      rw [hsplit, Finset.sum_union hdisj]
      have hnonneg : 0 ≤ ∑ p ∈ primesUpTo k, Real.log (p : ℝ) := by
        refine Finset.sum_nonneg fun p hp => ?_
        simp only [primesUpTo, Finset.mem_filter] at hp
        exact Real.log_nonneg (by exact_mod_cast hp.2.one_le)
      linarith
    exact le_trans hsum_ge hsub_le
  have htail_ub : (((Finset.Ioc k n).filter Nat.Prime).card : ℝ) * Real.log (n : ℝ) ≤
      (4 * Real.log 2) * (n : ℝ) := by
    have hth := chebyshevTheta_le n
    linarith
  have hpi_k_le : (primePi k : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 : primePi k ≤ k := by
      unfold primePi primesUpTo
      calc ((Finset.Icc 1 k).filter Nat.Prime).card ≤ (Finset.Icc 1 k).card := Finset.card_filter_le _ _
        _ = k := by rw [Nat.card_Icc]; omega
    have h2 : (k : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg k) (Nat.cast_nonneg n)]
      rw [sq]; exact_mod_cast hk_sq_le
    exact le_trans (by exact_mod_cast h1) h2
  have hsqrt_log : Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ 2 * (n : ℝ) := by
    have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hlog_sq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      have h := Real.log_pow (Real.sqrt (n : ℝ)) 2
      rw [Real.sq_sqrt (le_of_lt hn_pos)] at h
      push_cast at h; exact h
    have hlog_le : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hs_pos]
    have hsq_eq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hn_pos)
    nlinarith
  have hpi_mul : (primePi n : ℝ) * Real.log (n : ℝ) ≤ (4 * Real.log 2 + 2) * (n : ℝ) := by
    have hcardR : (primePi n : ℝ) = (primePi k : ℝ) + (((Finset.Ioc k n).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast hcard
    rw [hcardR, add_mul]
    have hk_mul : (primePi k : ℝ) * Real.log (n : ℝ) ≤ 2 * (n : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hpi_k_le (le_of_lt hlogn_pos)) hsqrt_log
    linarith
  rw [mul_div_assoc', le_div_iff₀ hlogn_pos]
  linarith

/-- Elementary induction: `2^m ≤ C(2m, m)` for all `m : ℕ`. -/
lemma two_pow_le_central_binom (m : ℕ) : 2 ^ m ≤ (2 * m).choose m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hstep : (k + 1) * (2 * (k + 1)).choose (k + 1) = (4 * k + 2) * (2 * k).choose k := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ 2 * (k + 1))
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
      have hsub1 : 2 * (k + 1) - (k + 1) = k + 1 := by omega
      have hsub2 : 2 * k - k = k := by omega
      rw [hsub1] at h1
      rw [hsub2] at h2
      have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
        have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [heq, Nat.factorial_succ, Nat.factorial_succ]; ring
      have hfac_k : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      have hmul : ((k + 1) * (2 * (k + 1)).choose (k + 1)) * ((k + 1) * k.factorial * k.factorial) =
          ((4 * k + 2) * (2 * k).choose k) * ((k + 1) * k.factorial * k.factorial) := by
        calc ((k + 1) * (2 * (k + 1)).choose (k + 1)) * ((k + 1) * k.factorial * k.factorial)
            = (2 * (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) * ((k + 1) * k.factorial) := by ring
          _ = (2 * (k + 1)).choose (k + 1) * (k + 1).factorial * (k + 1).factorial := by rw [← hfac_k]
          _ = (2 * (k + 1)).factorial := h1
          _ = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := hfac
          _ = (2 * k + 2) * (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := by rw [← h2]
          _ = ((4 * k + 2) * (2 * k).choose k) * ((k + 1) * k.factorial * k.factorial) := by ring
      have hne : (k + 1) * k.factorial * k.factorial ≠ 0 := by
        have hkf := Nat.factorial_ne_zero k
        positivity
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne) hmul
    have hge : (k + 1) * (2 * (2 * k).choose k) ≤ (k + 1) * (2 * (k + 1)).choose (k + 1) := by
      rw [hstep]
      have : 2 * (k + 1) ≤ 4 * k + 2 := by omega
      calc (k + 1) * (2 * (2 * k).choose k) = (2 * (k + 1)) * (2 * k).choose k := by ring
        _ ≤ (4 * k + 2) * (2 * k).choose k := Nat.mul_le_mul_right _ this
    have hge2 : 2 * (2 * k).choose k ≤ (2 * (k + 1)).choose (k + 1) :=
      Nat.le_of_mul_le_mul_left hge (Nat.succ_pos k)
    calc 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      _ ≤ 2 * (2 * k).choose k := Nat.mul_le_mul_left 2 ih
      _ ≤ (2 * (k + 1)).choose (k + 1) := hge2

/-- Kummer/Legendre prime-power bound on central binomial coefficients:
    for every prime `p` and `m ≥ 1`, `((2 * m).choose m).factorization p ≤ Nat.log p (2 * m)`. -/
theorem factorization_central_binom_le {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m) :
    ((2 * m).choose m).factorization p ≤ Nat.log p (2 * m) := by
  have hid := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
  have hsub : 2 * m - m = m := by omega
  rw [hsub] at hid
  have hch_ne : (2 * m).choose m ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hmf_ne : m.factorial ≠ 0 := Nat.factorial_ne_zero m
  have hval_eq : ((2 * m).choose m).factorization p + 2 * m.factorial.factorization p =
      (2 * m).factorial.factorization p := by
    have h := congrArg (fun k => k.factorization p) hid
    simp only [Nat.factorization_mul (mul_ne_zero hch_ne hmf_ne) hmf_ne,
      Nat.factorization_mul hch_ne hmf_ne, Finsupp.add_apply] at h
    omega
  let L := Nat.log p (2 * m)
  have hlt2m : 2 * m < p ^ (L + 1) := Nat.lt_pow_succ_log_self hp.one_lt (2 * m)
  have hltm : m < p ^ (L + 1) := by omega
  rw [legendre_factorial_upto hp hlt2m, legendre_factorial_upto hp hltm] at hval_eq
  have hterm_le : ∀ k ∈ Finset.Icc 1 L, (2 * m) / p ^ k ≤ 2 * (m / p ^ k) + 1 := by
    intro k _
    have hd_pos : 0 < p ^ k := pow_pos hp.pos k
    have hlt : m < p ^ k * (m / p ^ k + 1) := by
      have hdiv := Nat.div_add_mod m (p ^ k)
      have hmod := Nat.mod_lt m hd_pos
      nlinarith
    have h2lt : 2 * m < p ^ k * (2 * (m / p ^ k) + 2) := by linarith
    have hdiv_lt : (2 * m) / p ^ k < 2 * (m / p ^ k) + 2 :=
      (Nat.div_lt_iff_lt_mul hd_pos).mpr (by linarith)
    omega
  have hsum_le : ∑ k ∈ Finset.Icc 1 L, (2 * m) / p ^ k ≤
      ∑ k ∈ Finset.Icc 1 L, (2 * (m / p ^ k) + 1) := Finset.sum_le_sum hterm_le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at hsum_le
  have hcard : L + 1 - 1 = L := by omega
  rw [hcard] at hsum_le
  omega

/-- Lower bound on Chebyshev's `ψ(2m)`: `m * log 2 ≤ ψ(2m)` for all `m ≥ 1`. -/
theorem chebyshevPsi_lower {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.log 2 ≤ chebyshevPsi (2 * m) := by
  have hpow : (2 : ℝ) ^ m ≤ ((2 * m).choose m : ℝ) := by
    exact_mod_cast two_pow_le_central_binom m
  have hlog_lb : (m : ℝ) * Real.log 2 ≤ Real.log ((2 * m).choose m : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ m) hpow
    rwa [Real.log_pow] at h
  have hch_ne : (2 * m).choose m ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hprime_le : ∀ p ∈ ((2 * m).choose m).primeFactors, p ≤ 2 * m := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ (2 * m).choose m := Nat.dvd_of_mem_primeFactors hp
    have hid := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    have hdvd_fac : p ∣ (2 * m).factorial := by
      rw [← hid]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
    exact hpr.dvd_factorial.mp hdvd_fac
  have hlog_eq := log_eq_sum_factorization hch_ne hprime_le
  have hlog_ub : Real.log ((2 * m).choose m : ℝ) ≤ chebyshevPsi (2 * m) := by
    rw [hlog_eq]
    unfold chebyshevPsi primesUpTo
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
    have hval_le : (((2 * m).choose m).factorization p : ℝ) ≤ (Nat.log p (2 * m) : ℝ) := by
      exact_mod_cast factorization_central_binom_le hp.2 hm
    exact mul_le_mul_of_nonneg_right hval_le hlog_nonneg
  exact le_trans hlog_lb hlog_ub

/-- Upper bound `ψ(n) ≤ π(n) * log n` for all `n ≥ 1`. -/
lemma chebyshevPsi_le_pi_mul_log {n : ℕ} (hn : 1 ≤ n) :
    chebyshevPsi n ≤ (primePi n : ℝ) * Real.log (n : ℝ) := by
  unfold chebyshevPsi primePi
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => ?_
  simp only [primesUpTo, Finset.mem_filter] at hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.2.pos
  have hpow : p ^ (Nat.log p n) ≤ n := Nat.pow_log_le_self p (by omega)
  have hpowR : ((p : ℝ) ^ (Nat.log p n)) ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (pow_pos hp_pos (Nat.log p n)) hpowR
  rwa [Real.log_pow] at hlog

/-- **Chebyshev's Lower Bound on the Prime Counting Function**:
    For EVERY `n ≥ 2`, `(log 2 / 3) * (n / log n) ≤ π(n)`. -/
theorem chebyshev_pi_lower {n : ℕ} (hn : 2 ≤ n) :
    (Real.log 2 / 3) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (primePi n : ℝ) := by
  let m := n / 2
  have hm : 1 ≤ m := by omega
  have h2m_le : 2 * m ≤ n := by omega
  have hn_le_3m : n ≤ 3 * m := by omega
  have hpi_mono : primePi (2 * m) ≤ primePi n := by
    unfold primePi primesUpTo
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h2m_le))
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_mono : Real.log ((2 * m : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast h2m_le)
  have h1 : (m : ℝ) * Real.log 2 ≤ (primePi (2 * m) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) :=
    le_trans (chebyshevPsi_lower hm) (chebyshevPsi_le_pi_mul_log (by omega))
  have h2 : (primePi (2 * m) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) ≤
      (primePi n : ℝ) * Real.log (n : ℝ) := by
    have hpiR : (primePi (2 * m) : ℝ) ≤ (primePi n : ℝ) := by exact_mod_cast hpi_mono
    have hlog2m_nn : 0 ≤ Real.log ((2 * m : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * m))
    exact mul_le_mul hpiR hlog_mono hlog2m_nn (Nat.cast_nonneg _)
  have h3 : (Real.log 2 / 3) * (n : ℝ) ≤ (m : ℝ) * Real.log 2 := by
    have hnR : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hn_le_3m
    have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
    nlinarith
  rw [mul_div_assoc', div_le_iff₀ hlog_pos]
  linarith

/-- **Chebyshev's Prime Counting Theorem (1850)**:
    For EVERY integer `n ≥ 2`,
    `(log 2 / 3) * (n / log n) ≤ π(n) ≤ (4 log 2 + 2) * (n / log n)`. -/
theorem chebyshev_prime_counting_theorem {n : ℕ} (hn : 2 ≤ n) :
    (Real.log 2 / 3) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (primePi n : ℝ) ∧
    (primePi n : ℝ) ≤ (4 * Real.log 2 + 2) * ((n : ℝ) / Real.log (n : ℝ)) :=
  ⟨chebyshev_pi_lower hn, chebyshev_pi_upper hn⟩

/-! ## Section 4: Dyadic Prime Tail Bound and Mertens' First Theorem (1874) -/

/-- Mertens' weighted prime reciprocal sum `M(n) = ∑_{p ≤ n} (log p) / p`. -/
noncomputable def mertensSum (n : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo n, Real.log (p : ℝ) / (p : ℝ)

/-- Elementary Stirling-free bounds on `log(n!)`:
    for every `n ≥ 1`, `n log n - n ≤ log(n!) ≤ n log n`. -/
theorem log_factorial_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) ∧
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  constructor
  · -- Lower bound via n^n / n! ≤ exp(n)
    have hexp_bound : ∀ k : ℕ, ((k : ℝ) ^ k) / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ j ih =>
        by_cases hj : j = 0
        · subst hj
          simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
          linarith [Real.add_one_le_exp (1 : ℝ)]
        · have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
          have h1 : (1 + 1 / (j : ℝ)) ^ j ≤ Real.exp 1 := by
            have hstep : 1 + 1 / (j : ℝ) ≤ Real.exp (1 / (j : ℝ)) := by
              linarith [Real.add_one_le_exp (1 / (j : ℝ))]
            have hpow := pow_le_pow_left₀ (by positivity) hstep j
            rw [← Real.exp_nat_mul] at hpow
            have hmul : (j : ℝ) * (1 / (j : ℝ)) = 1 := by field_simp [ne_of_gt hj_pos]
            rwa [hmul] at hpow
          have hfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hrat : (((j + 1 : ℕ) : ℝ) ^ (j + 1)) / ((j + 1).factorial : ℝ) =
              (1 + 1 / (j : ℝ)) ^ j * (((j : ℝ) ^ j) / (j.factorial : ℝ)) := by
            rw [hfac, pow_succ]
            push_cast
            have h1p : (j : ℝ) + 1 = (j : ℝ) * (1 + 1 / (j : ℝ)) := by
              field_simp [ne_of_gt hj_pos]
            rw [h1p, mul_pow]
            have hne1 : (j : ℝ) ≠ 0 := ne_of_gt hj_pos
            have hne2 : 1 + 1 / (j : ℝ) ≠ 0 := by positivity
            have hne3 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
            field_simp [hne1, hne2, hne3]
          rw [hrat]
          have hmul := mul_le_mul h1 ih (by positivity) (le_of_lt (Real.exp_pos 1))
          rw [← Real.exp_add] at hmul
          push_cast
          linarith [show Real.exp (1 + (j : ℝ)) = Real.exp ((j : ℝ) + 1) by ring_nf]
    have hlog := Real.log_le_log (by positivity : 0 < ((n : ℝ) ^ n) / (n.factorial : ℝ)) (hexp_bound n)
    rw [Real.log_div (by positivity) (ne_of_gt hfac_pos), Real.log_pow, Real.log_exp] at hlog
    linarith
  · -- Upper bound via n! ≤ n^n
    have hfac_le : ∀ k : ℕ, k.factorial ≤ k ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ j ih =>
        rw [Nat.factorial_succ, _root_.pow_succ']
        exact Nat.mul_le_mul_left (j + 1) (le_trans ih (Nat.pow_le_pow_left (Nat.le_succ j) j))
    have hfac_leR : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast hfac_le n
    have hlog := Real.log_le_log hfac_pos hfac_leR
    rwa [Real.log_pow] at hlog

/-- **Dyadic Prime Tail Bound**:
    For every `n : ℕ`, `∑_{p ≤ n} (log p) / (p * (p - 1)) ≤ 8 * log 2`. -/
theorem dyadic_prime_tail_bound (n : ℕ) :
    ∑ p ∈ primesUpTo n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 * Real.log 2 := by
  let block : ℕ → Finset ℕ := fun j =>
    (primesUpTo n).filter (fun p => Nat.log 2 p = j)
  have hbiUnion : primesUpTo n = (Finset.Icc 1 n).biUnion block := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_Icc, block, Finset.mem_filter]
    constructor
    · intro hp
      have hp' := hp
      simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp'
      refine ⟨Nat.log 2 p, ⟨?_, ?_⟩, hp, rfl⟩
      · exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hp'.2.two_le)
      · have hlt : Nat.log 2 p < p := by
          by_contra hge
          push Not at hge
          have h1 : p < 2 ^ p := Nat.lt_two_pow_self
          have h2 : 2 ^ p ≤ 2 ^ Nat.log 2 p := Nat.pow_le_pow_right (by norm_num) hge
          have h3 : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 hp'.2.ne_zero
          omega
        omega
    · rintro ⟨_, _, hp, _⟩
      exact hp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 n) : Set ℕ) block := by
    intro i _ j _ hij
    change Disjoint (block i) (block j)
    rw [Finset.disjoint_left]
    intro p hpi hpj
    simp only [block, Finset.mem_filter] at hpi hpj
    exact hij (hpi.2.symm.trans hpj.2)
  have hsum_eq : ∑ p ∈ primesUpTo n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) =
      ∑ j ∈ Finset.Icc 1 n, ∑ p ∈ block j, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    conv_lhs => rw [hbiUnion]
    exact Finset.sum_biUnion hdisj
  rw [hsum_eq]
  have hblock_le : ∀ j ∈ Finset.Icc 1 n,
      ∑ p ∈ block j, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        (8 * Real.log 2) * ((1 / 2 : ℝ) ^ j) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hden_ge : ∀ p ∈ block j, ((2 : ℝ) ^ j) ^ 2 / 2 ≤ (p : ℝ) * ((p : ℝ) - 1) := by
      intro p hp
      simp only [block, Finset.mem_filter] at hp
      have hpr : p.Prime := (Finset.mem_filter.mp hp.1).2
      have hge : 2 ^ j ≤ p := by
        rw [← hp.2]
        exact Nat.pow_log_le_self 2 hpr.ne_zero
      have hgeR : (2 : ℝ) ^ j ≤ (p : ℝ) := by exact_mod_cast hge
      have h2j_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
        have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj.1
        exact_mod_cast this
      have hpm1 : (2 : ℝ) ^ j / 2 ≤ (p : ℝ) - 1 := by linarith
      nlinarith
    have hsum1 : ∑ p ∈ block j, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ∑ p ∈ block j, Real.log (p : ℝ) / (((2 : ℝ) ^ j) ^ 2 / 2) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      exact div_le_div_of_nonneg_left hlog_nn (by positivity) (hden_ge p hp)
    rw [← Finset.sum_div] at hsum1
    have hsub : block j ⊆ primesUpTo (2 ^ (j + 1)) := by
      intro p hp
      simp only [block, primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      have hlt : p < 2 ^ (j + 1) := by
        rw [← hp.2]; exact Nat.lt_pow_succ_log_self (by norm_num) p
      exact ⟨⟨hp.1.1.1, le_of_lt hlt⟩, hp.1.2⟩
    have hsum_theta : ∑ p ∈ block j, Real.log (p : ℝ) ≤ chebyshevTheta (2 ^ (j + 1)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
      simp only [primesUpTo, Finset.mem_filter] at hp
      exact Real.log_nonneg (by exact_mod_cast hp.2.one_le)
    have hth := chebyshevTheta_le (2 ^ (j + 1))
    have hth' : chebyshevTheta (2 ^ (j + 1)) ≤ (4 * Real.log 2) * (2 : ℝ) ^ j := by
      have hcast : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j := by
        push_cast; rw [pow_succ]; ring
      rw [hcast] at hth
      linarith
    have hdiv : (∑ p ∈ block j, Real.log (p : ℝ)) / (((2 : ℝ) ^ j) ^ 2 / 2) ≤
        ((4 * Real.log 2) * (2 : ℝ) ^ j) / (((2 : ℝ) ^ j) ^ 2 / 2) :=
      div_le_div_of_nonneg_right (le_trans hsum_theta hth') (by positivity)
    have hsimp : ((4 * Real.log 2) * (2 : ℝ) ^ j) / (((2 : ℝ) ^ j) ^ 2 / 2) =
        (8 * Real.log 2) * ((1 / 2 : ℝ) ^ j) := by
      rw [one_div, inv_pow]
      field_simp [ne_of_gt h2j_pos]
      ring
    linarith
  have hsum_all := Finset.sum_le_sum hblock_le
  rw [← Finset.mul_sum] at hsum_all
  have hgeom : ∑ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ j ≤ 1 := by
    have hIcc : ∑ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ j =
        ∑ k ∈ Finset.range n, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      have hbij : Finset.Icc 1 n = (Finset.range n).image (fun k => k + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hx; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      rw [hbij, Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun k _ => by rw [_root_.pow_succ']
    rw [hIcc, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    have hsimp : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ n := by ring
    linarith
  have h8log2 : 0 ≤ 8 * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  nlinarith

/-- **Mertens' First Theorem (1874)**:
    For EVERY integer `n ≥ 1`,
    `log n - (1 + 8 log 2) ≤ ∑_{p ≤ n} (log p) / p ≤ log n + 2 log 2`,
    and in particular `|∑_{p ≤ n} (log p) / p - log n| ≤ 1 + 8 log 2`. -/
theorem mertens_first_theorem {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) - (1 + 8 * Real.log 2) ≤ mertensSum n ∧
    mertensSum n ≤ Real.log (n : ℝ) + 2 * Real.log 2 ∧
    |mertensSum n - Real.log (n : ℝ)| ≤ 1 + 8 * Real.log 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprime_fac : ∀ p ∈ (n.factorial).primeFactors, p ≤ n := by
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)
  have hlog_fac := log_eq_sum_factorization (Nat.factorial_ne_zero n) hprime_fac
  have hsplit_sum : Real.log (n.factorial : ℝ) =
      (∑ p ∈ primesUpTo n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) +
      (∑ p ∈ primesUpTo n, (∑ k ∈ Finset.Icc 2 n, ((n / p ^ k : ℕ) : ℝ)) * Real.log (p : ℝ)) := by
    rw [hlog_fac, ← Finset.sum_add_distrib]
    unfold primesUpTo
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    rw [legendre_factorial hp.2 n]
    have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : 1 ∉ Finset.Icc 2 n := by simp
    rw [hIcc, Finset.sum_insert hnotmem, pow_one, Nat.cast_add, Nat.cast_sum, add_mul]
  let S1 : ℝ := ∑ p ∈ primesUpTo n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)
  let S2 : ℝ := ∑ p ∈ primesUpTo n, (∑ k ∈ Finset.Icc 2 n, ((n / p ^ k : ℕ) : ℝ)) * Real.log (p : ℝ)
  have hS1_ub : S1 ≤ (n : ℝ) * mertensSum n := by
    dsimp only [S1]; unfold mertensSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [primesUpTo, Finset.mem_filter] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.2.pos
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
    have hdiv_le : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      exact_mod_cast Nat.div_mul_le_self n p
    have hmul := mul_le_mul_of_nonneg_right hdiv_le hlog_nn
    linarith [show (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) = (n : ℝ) / (p : ℝ) * Real.log (p : ℝ) by ring]
  have hS1_lb : (n : ℝ) * mertensSum n - chebyshevTheta n ≤ S1 := by
    dsimp only [S1]; unfold mertensSum chebyshevTheta
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [primesUpTo, Finset.mem_filter] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.2.pos
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
    have hdiv_lb : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hmod := Nat.div_add_mod n p
      have hlt : n % p < p := Nat.mod_lt n hp.2.pos
      have hltR : (n : ℝ) < (p : ℝ) * ((n / p : ℕ) : ℝ) + (p : ℝ) := by
        have h1 : n < p * (n / p) + p := by omega
        exact_mod_cast h1
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv_lb hlog_nn
    linarith [show (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
      ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) by ring]
  have hS2_nn : 0 ≤ S2 := by
    refine Finset.sum_nonneg fun p hp => ?_
    simp only [primesUpTo, Finset.mem_filter] at hp
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hlog_nn
  have hS2_ub : S2 ≤ (8 * Real.log 2) * (n : ℝ) := by
    have h1 : S2 ≤ (n : ℝ) * ∑ p ∈ primesUpTo n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      dsimp only [S2]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      simp only [primesUpTo, Finset.mem_filter] at hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      have hinner : ∑ k ∈ Finset.Icc 2 n, ((n / p ^ k : ℕ) : ℝ) ≤
          (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hstep1 : ∑ k ∈ Finset.Icc 2 n, ((n / p ^ k : ℕ) : ℝ) ≤
            ∑ k ∈ Finset.Icc 2 n, (n : ℝ) * ((1 / (p : ℝ)) ^ k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpk_pos]
          exact_mod_cast Nat.div_mul_le_self n (p ^ k)
        rw [← Finset.mul_sum] at hstep1
        have hgeom : ∑ k ∈ Finset.Icc 2 n, (1 / (p : ℝ)) ^ k ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          by_cases hn2 : n < 2
          · have hemp : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
            have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            rw [hemp]; simp; positivity
          · have hbij : Finset.Icc 2 n = (Finset.range (n - 1)).image (fun j => j + 2) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
              constructor
              · intro hx; exact ⟨x - 2, by omega, by omega⟩
              · rintro ⟨j, hj, rfl⟩; omega
            rw [hbij, Finset.sum_image (fun a _ b _ h => by omega)]
            have hfac : ∑ j ∈ Finset.range (n - 1), (1 / (p : ℝ)) ^ (j + 2) =
                (1 / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range (n - 1), (1 / (p : ℝ)) ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by rw [pow_add, mul_comm]
            rw [hfac]
            have hne1 : (1 / (p : ℝ)) ≠ 1 := by
              intro heq
              have : (p : ℝ) = 1 := by field_simp [ne_of_gt hp_pos] at heq; linarith
              linarith
            rw [geom_sum_eq hne1]
            have h1mp_pos : 0 < 1 - 1 / (p : ℝ) := by
              rw [sub_pos, div_lt_one hp_pos]; linarith
            have hnum_le : ((1 / (p : ℝ)) ^ (n - 1) - 1) / (1 / (p : ℝ) - 1) ≤ 1 / (1 - 1 / (p : ℝ)) := by
              have hflip : ((1 / (p : ℝ)) ^ (n - 1) - 1) / (1 / (p : ℝ) - 1) =
                  (1 - (1 / (p : ℝ)) ^ (n - 1)) / (1 - 1 / (p : ℝ)) := by
                rw [← neg_div_neg_eq]
                congr 1 <;> ring
              rw [hflip]
              refine div_le_div_of_nonneg_right ?_ (le_of_lt h1mp_pos)
              have : 0 ≤ (1 / (p : ℝ)) ^ (n - 1) := by positivity
              linarith
            have hmul := mul_le_mul_of_nonneg_left hnum_le (by positivity : 0 ≤ (1 / (p : ℝ)) ^ 2)
            have hsimp : (1 / (p : ℝ)) ^ 2 * (1 / (1 - 1 / (p : ℝ))) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
              have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
              have h1mp : 1 - 1 / (p : ℝ) ≠ 0 := ne_of_gt h1mp_pos
              field_simp [ne_of_gt hp_pos, hpm1, h1mp]
            linarith
        exact le_trans hstep1 (by
          have := mul_le_mul_of_nonneg_left hgeom (le_of_lt hn_pos)
          linarith [show (n : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) = (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) by ring])
      have hmul := mul_le_mul_of_nonneg_right hinner hlog_nn
      linarith [show (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) =
        (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) * Real.log (p : ℝ) by ring]
    have htail := dyadic_prime_tail_bound n
    nlinarith
  obtain ⟨hfac_lb, hfac_ub⟩ := log_factorial_bounds hn
  have htheta := chebyshevTheta_le n
  have hlb_mul : (n : ℝ) * (Real.log (n : ℝ) - (1 + 8 * Real.log 2)) ≤ (n : ℝ) * mertensSum n := by
    change Real.log (n.factorial : ℝ) = S1 + S2 at hsplit_sum
    linarith
  have hub_mul : (n : ℝ) * mertensSum n ≤ (n : ℝ) * (Real.log (n : ℝ) + 2 * Real.log 2) := by
    change Real.log (n.factorial : ℝ) = S1 + S2 at hsplit_sum
    linarith
  have hlb : Real.log (n : ℝ) - (1 + 8 * Real.log 2) ≤ mertensSum n :=
    le_of_mul_le_mul_left hlb_mul hn_pos
  have hub : mertensSum n ≤ Real.log (n : ℝ) + 2 * Real.log 2 :=
    le_of_mul_le_mul_left hub_mul hn_pos
  have habs : |mertensSum n - Real.log (n : ℝ)| ≤ 1 + 8 * Real.log 2 := by
    rw [abs_le]
    have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
    constructor <;> linarith
  exact ⟨hlb, hub, habs⟩

end ChebyshevMertens
