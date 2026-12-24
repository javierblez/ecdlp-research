import Mathlib

/-!
# T-7783 (D-08): Deuring's Hasse Invariant Polynomial `H_p(λ)`, Legendre Curve Point-Count
Congruence `#E_λ(𝔽_p) ≡ 1 - (-1)^m H_p(λ) (mod p)`, and Picard-Fuchs Differential Equation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only, no `native_decide`
or `#` commands) of Silverman Ch. V Theorem 4.1 for every odd prime `p` (`m = (p - 1) / 2`):

1. **Hasse Polynomial & Legendre Coefficient Identity**:
   - `hassePoly p = ∑ i ∈ range (m + 1), C (C(m, i)^2) * X^i` in `(ZMod p)[X]`.
   - `hassePoly_coeff`, `hassePoly_natDegree`, `hassePoly_monic`, `hassePoly_eval_zero`,
     `hassePoly_eval_one_ne_zero`.
   - `coeff_legendre_pow_eq_hassePoly`:
     `coeff (p - 1) ((X * (X - 1) * (X - C λ))^m) = (-1)^m * (hassePoly p).eval λ`.
2. **Power-Sum Lemma, Euler's Criterion, & Legendre Point-Count Congruence**:
   - `sum_pow_zmod`: for `k < 2 * (p - 1)`, `∑ x : ZMod p, x^k = if k = p - 1 then -1 else 0`.
   - `card_sq_eq_zmod`: `((Finset.univ.filter fun y : ZMod p => y^2 = c).card : ZMod p) = 1 + c^m`.
   - `legendrePointCount_mod_p`:
     `(legendrePointCount p λ : ZMod p) = 1 - (-1)^m * (hassePoly p).eval λ`.
   - `legendre_supersingular_iff`: `p ∣ (legendrePointCount p λ - 1) ↔ (hassePoly p).eval λ = 0`,
     plus Frobenius trace `((p + 1 - legendrePointCount p λ : ℤ) : ZMod p) = (-1)^m * H_p(λ)`.
   - `legendre_mathlib_card_eq`: exact equality `Fintype.card (legendreCurve p λ).Point = legendrePointCount p λ`
     for `λ ≠ 0, λ ≠ 1` on Mathlib's `WeierstrassCurve.Affine.Point`.
3. **Picard-Fuchs Differential Equation & Separability (Simple Roots)**:
   - `picard_fuchs_ode`: `4 * X * (1 - X) * H_p'' + 4 * (1 - 2 * X) * H_p' - H_p = 0`.
   - `picard_fuchs_iter`: `4 * X * (1 - X) * H_p^{(n+2)} + 4 * (n + 1) * (1 - 2 * X) * H_p^{(n+1)} - (2 * n + 1)^2 * H_p^{(n)} = 0`.
   - `hassePoly_no_repeated_root`: no repeated root in any field extension `K` of `ZMod p`.
   - `hassePoly_separable`: `(hassePoly p).Separable`.
-/

namespace DeuringHasse

open Polynomial Finset WeierstrassCurve

noncomputable section

/-! ### Part 1: Hasse Polynomial `H_p(T)` and Coefficient of `X^(p-1)` in `(X(X-1)(X-λ))^m` -/

/-- Deuring's Hasse invariant polynomial `H_p(T) = ∑_{i=0}^{m} C(m, i)² T^i` in `(ZMod p)[T]`,
where `m = (p - 1) / 2`. -/
def hassePoly (p : ℕ) : Polynomial (ZMod p) :=
  ∑ i ∈ range ((p - 1) / 2 + 1),
    C ((((Nat.choose ((p - 1) / 2) i) ^ 2 : ℕ) : ZMod p)) * X ^ i

lemma odd_prime_half {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 * ((p - 1) / 2) = p - 1 ∧ 0 < (p - 1) / 2 ∧ (p - 1) / 2 < p := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  obtain ⟨k, hk⟩ := hodd
  omega

lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact hp2 (by omega)

lemma four_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (4 : ZMod p) ≠ 0 := by
  have h2 := two_ne_zero_zmod (p := p) hp2
  have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
  rw [h4]
  exact mul_ne_zero h2 h2

lemma coeff_finset_sum_poly {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

lemma eval_finset_sum_poly {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, eval_add, ih, Finset.sum_insert ha]

theorem hassePoly_coeff (p k : ℕ) :
    (hassePoly p).coeff k =
      if k ≤ (p - 1) / 2 then ((((Nat.choose ((p - 1) / 2) k) ^ 2 : ℕ) : ZMod p)) else 0 := by
  unfold hassePoly
  rw [coeff_finset_sum_poly]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [mem_range, Nat.lt_succ_iff]

theorem hassePoly_coeff_eq_choose (p k : ℕ) :
    (hassePoly p).coeff k = ((((Nat.choose ((p - 1) / 2) k) ^ 2 : ℕ) : ZMod p)) := by
  rw [hassePoly_coeff]
  split_ifs with hk
  · rfl
  · have hlt : (p - 1) / 2 < k := Nat.lt_of_not_ge hk
    simp [Nat.choose_eq_zero_of_lt hlt]

theorem hassePoly_natDegree {p : ℕ} [Fact p.Prime] :
    (hassePoly p).natDegree = (p - 1) / 2 := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [hassePoly_coeff]
    simp [Nat.not_le.mpr hn]
  · refine le_natDegree_of_ne_zero ?_
    rw [hassePoly_coeff_eq_choose, Nat.choose_self]
    simp

theorem hassePoly_monic {p : ℕ} [Fact p.Prime] :
    (hassePoly p).Monic := by
  rw [Monic, leadingCoeff, hassePoly_natDegree, hassePoly_coeff_eq_choose, Nat.choose_self]
  simp

theorem hassePoly_eval_zero (p : ℕ) :
    (hassePoly p).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, hassePoly_coeff_eq_choose, Nat.choose_zero_right]
  simp

/-- `H_p(1) = C(p - 1, m) ≠ 0` in `ZMod p` for every odd prime `p`. -/
theorem hassePoly_eval_one_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (hassePoly p).eval 1 ≠ 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨h2m, _, _⟩ := odd_prime_half hp hp2
  set m := (p - 1) / 2
  have hev : (hassePoly p).eval 1 = ((Nat.choose (2 * m) m : ℕ) : ZMod p) := by
    unfold hassePoly
    rw [eval_finset_sum_poly]
    simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    rw [← Nat.cast_sum]
    congr 1
    -- Vandermonde's identity: ∑_{i=0}^m C(m, i)^2 = C(2m, m)
    have hv := Nat.add_choose_eq m m m
    rw [← two_mul] at hv
    rw [hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i * m.choose j)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [Nat.choose_symm him, sq]
  rw [hev, h2m]
  intro h0
  have hdvd : p ∣ Nat.choose (p - 1) m := (ZMod.natCast_eq_zero_iff _ p).mp h0
  have hfac : Nat.choose (p - 1) m * m.factorial * (p - 1 - m).factorial = (p - 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hpdvd : p ∣ (p - 1).factorial := by
    rw [← hfac]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  have hle : p ≤ p - 1 := (hp.dvd_factorial).mp hpdvd
  omega

/-- Binomial expansion coefficient of `(X - C c)^m` over any commutative ring. -/
lemma coeff_X_sub_C_pow {R : Type*} [CommRing R] (c : R) (m j : ℕ) (hj : j ≤ m) :
    ((X - C c) ^ m).coeff j = (-c) ^ (m - j) * (Nat.choose m j : R) := by
  have hsub : X - C c = X + C (-c) := by simp [sub_eq_add_neg]
  rw [hsub, add_pow, coeff_finset_sum_poly]
  have hterm : ∀ i ∈ range (m + 1),
      (X ^ i * C (-c) ^ (m - i) * ((m.choose i : ℕ) : Polynomial R)).coeff j =
        if j = i then (-c) ^ (m - i) * (m.choose i : R) else 0 := by
    intro i _
    rw [← C_pow, mul_assoc, ← C_eq_natCast, ← C_mul, mul_comm (X ^ i), coeff_C_mul, coeff_X_pow]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  simp [mem_range, Nat.lt_succ_iff.mpr hj]

/-- **Deuring's Coefficient Identity**: the coefficient of `X^(p-1)` in `(X(X - 1)(X - λ))^m`
equals `(-1)^m * H_p(λ)` in `ZMod p`. -/
theorem coeff_legendre_pow_eq_hassePoly {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (lam : ZMod p) :
    ((X * (X - 1) * (X - C lam)) ^ ((p - 1) / 2)).coeff (p - 1) =
      (-1 : ZMod p) ^ ((p - 1) / 2) * (hassePoly p).eval lam := by
  obtain ⟨h2m, _, _⟩ := odd_prime_half (Fact.out : p.Prime) hp2
  set m := (p - 1) / 2
  have hp1 : p - 1 = m + m := by omega
  have hfac : (X * (X - 1) * (X - C lam)) ^ m = ((X - 1) ^ m * (X - C lam) ^ m) * X ^ m := by
    rw [mul_pow, mul_pow]; ring
  change ((X * (X - 1) * (X - C lam)) ^ m).coeff (p - 1) = (-1 : ZMod p) ^ m * (hassePoly p).eval lam
  rw [hfac, hp1, coeff_mul_X_pow, coeff_mul]
  trans (∑ i ∈ range (m + 1),
      ((X - 1 : Polynomial (ZMod p)) ^ m).coeff i * ((X - C lam) ^ m).coeff (m - i))
  · exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((X - 1 : Polynomial (ZMod p)) ^ m).coeff i * ((X - C lam) ^ m).coeff j) m
  have hterm : ∀ i ∈ range (m + 1),
      ((X - 1 : Polynomial (ZMod p)) ^ m).coeff i * ((X - C lam) ^ m).coeff (m - i) =
        (-1 : ZMod p) ^ m * (((Nat.choose m i ^ 2 : ℕ) : ZMod p) * lam ^ i) := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hmi : m - i ≤ m := Nat.sub_le m i
    have h1 : ((X - 1 : Polynomial (ZMod p)) ^ m).coeff i =
        (-1 : ZMod p) ^ (m - i) * (Nat.choose m i : ZMod p) := by
      simpa using coeff_X_sub_C_pow (1 : ZMod p) m i him
    have h2 : ((X - C lam) ^ m).coeff (m - i) =
        (-lam) ^ (m - (m - i)) * (Nat.choose m (m - i) : ZMod p) :=
      coeff_X_sub_C_pow lam m (m - i) hmi
    rw [h1, h2, Nat.sub_sub_self him, Nat.choose_symm him]
    have hneg : (-lam) ^ i = (-1 : ZMod p) ^ i * lam ^ i := by
      rw [neg_eq_neg_one_mul, mul_pow]
    have hpow : (-1 : ZMod p) ^ (m - i) * (-1 : ZMod p) ^ i = (-1 : ZMod p) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel him]
    push_cast
    calc ((-1 : ZMod p) ^ (m - i) * (m.choose i : ZMod p)) * ((-lam) ^ i * (m.choose i : ZMod p))
        = ((-1 : ZMod p) ^ (m - i) * (-1 : ZMod p) ^ i) * (((m.choose i : ZMod p) ^ 2) * lam ^ i) := by
            rw [hneg]; ring
      _ = (-1 : ZMod p) ^ m * (((m.choose i : ZMod p) ^ 2) * lam ^ i) := by rw [hpow]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  unfold hassePoly
  rw [eval_finset_sum_poly]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rfl

/-! ### Part 2: Power-Sum Lemma, Euler's Criterion, and Legendre Point-Count Congruence -/

/-- **Power-sum lemma in `ZMod p`**: for `k < 2 * (p - 1)`,
`∑ x : ZMod p, x^k = -1` if `k = p - 1`, and `0` otherwise. -/
theorem sum_pow_zmod {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < 2 * (p - 1)) :
    (∑ x : ZMod p, x ^ k) = if k = p - 1 then (-1 : ZMod p) else 0 := by
  have hp : p.Prime := Fact.out
  by_cases hk0 : k = 0
  · subst hk0
    have hne : (0 : ℕ) ≠ p - 1 := by have := hp.two_le; omega
    simp [hne]
  · by_cases hkp : k = p - 1
    · subst hkp
      simp only [↓reduceIte]
      have h0 : (0 : ZMod p) ^ (p - 1) = 0 := zero_pow (by have := hp.two_le; omega)
      have hsplit : (∑ x : ZMod p, x ^ (p - 1)) =
          (0 : ZMod p) ^ (p - 1) + ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (p - 1) :=
        (Finset.add_sum_erase Finset.univ (fun x : ZMod p => x ^ (p - 1)) (Finset.mem_univ 0)).symm
      rw [hsplit, h0, zero_add]
      have h1 : ∀ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (p - 1) = 1 := fun x hx =>
        ZMod.pow_card_sub_one_eq_one (Finset.ne_of_mem_erase hx)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
    · simp only [hkp, ↓reduceIte]
      -- Pick a generator g of the cyclic group (ZMod p)ˣ of order p - 1
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
      have hndvd : ¬ (p - 1) ∣ k := by
        intro hdvd
        obtain ⟨q, hq⟩ := hdvd
        have hq0 : q ≠ 0 := fun h0 => hk0 (by rw [hq, h0, mul_zero])
        have hq1 : q ≠ 1 := fun h1 => hkp (by rw [hq, h1, mul_one])
        have hq2 : 2 ≤ q := by omega
        have hp1 : 0 < p - 1 := by have := hp.two_le; omega
        nlinarith
      have hgk_ne : (g : ZMod p) ^ k ≠ 1 := by
        intro h1
        have hu : g ^ k = 1 := Units.ext (by simpa using h1)
        exact hndvd (hord ▸ orderOf_dvd_of_pow_eq_one hu)
      have hmul : (g : ZMod p) ^ k * (∑ x : ZMod p, x ^ k) = ∑ x : ZMod p, x ^ k := by
        rw [Finset.mul_sum]
        have hterm : ∀ x : ZMod p, (g : ZMod p) ^ k * x ^ k = ((g : ZMod p) * x) ^ k :=
          fun x => (mul_pow _ _ k).symm
        simp_rw [hterm]
        exact Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) _ _ (fun _ => rfl)
      have hzero : ((g : ZMod p) ^ k - 1) * (∑ x : ZMod p, x ^ k) = 0 := by linear_combination hmul
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hgk_ne)

/-- **Euler's Criterion Square-Root Count**: for every `c : ZMod p` (`p` odd prime, `m = (p - 1)/2`),
the number of `y : ZMod p` with `y² = c` equals `1 + c^m` in `ZMod p`. -/
theorem card_sq_eq_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) :
    ((Finset.univ.filter fun y : ZMod p => y ^ 2 = c).card : ZMod p) =
      1 + c ^ ((p - 1) / 2) := by
  have hp : p.Prime := Fact.out
  obtain ⟨h2m, hm_pos, _⟩ := odd_prime_half hp hp2
  set m := (p - 1) / 2
  by_cases hc : c = 0
  · subst hc
    have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [hset, Finset.card_singleton, zero_pow (Nat.ne_of_gt hm_pos)]
    simp
  · by_cases hsq : ∃ y : ZMod p, y ^ 2 = c
    · obtain ⟨y, rfl⟩ := hsq
      have hy0 : y ≠ 0 := fun h0 => hc (by simp [h0])
      have hyneg : y ≠ -y := fun h => by
        have h2y : (2 : ZMod p) * y = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2y).elim (two_ne_zero_zmod hp2) hy0
      have hset : (Finset.univ.filter fun z : ZMod p => z ^ 2 = y ^ 2) = {y, -y} := by
        ext z
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · intro hz
          have hfac : (z - y) * (z + y) = 0 := by linear_combination hz
          rcases mul_eq_zero.mp hfac with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
        · rintro (rfl | rfl) <;> ring
      rw [hset, Finset.card_pair hyneg, ← pow_mul, h2m, ZMod.pow_card_sub_one_eq_one hy0]
      norm_num
    · have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = c) = ∅ := by
        ext y; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact fun hy => hsq ⟨y, hy⟩
      rw [hset, Finset.card_empty, Nat.cast_zero]
      -- Show c^m = -1
      have hcm_sq : (c ^ m) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, h2m, ZMod.pow_card_sub_one_eq_one hc]
      have hcm_ne1 : c ^ m ≠ 1 := by
        intro h1
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
        have hord : orderOf g = p - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
        let u : (ZMod p)ˣ := Units.mk0 c hc
        obtain ⟨n, hn⟩ : ∃ n : ℕ, g ^ n = u := mem_powers_iff_mem_zpowers.mpr (hg u)
        have hgnm : g ^ (n * m) = 1 := by
          rw [pow_mul, hn]
          exact Units.ext (by simpa [u] using h1)
        have hdvd : 2 * m ∣ n * m := by
          rw [h2m, ← hord]
          exact orderOf_dvd_of_pow_eq_one hgnm
        have h2n : 2 ∣ n := (mul_dvd_mul_iff_right (Nat.ne_of_gt hm_pos)).mp hdvd
        obtain ⟨r, rfl⟩ := h2n
        apply hsq
        refine ⟨(g ^ r : (ZMod p)ˣ), ?_⟩
        have hgr : (g ^ r) ^ 2 = u := by rw [← pow_mul, mul_comm, hn]
        simpa [u] using congrArg Units.val hgr
      have hfac : (c ^ m - 1) * (c ^ m + 1) = 0 := by linear_combination hcm_sq
      have hneg1 : c ^ m + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hcm_ne1)
      linear_combination -hneg1

/-- Number of affine points on `E_λ : y² = x(x - 1)(x - λ)` over `ZMod p`. -/
def legendreAffineCount (p : ℕ) [NeZero p] (lam : ZMod p) : ℕ :=
  (Finset.univ.filter fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - lam)).card

/-- Total projective point count `#E_λ(𝔽_p) = 1 + #{(x, y) ∈ 𝔽_p² | y² = x(x - 1)(x - λ)}`. -/
def legendrePointCount (p : ℕ) [NeZero p] (lam : ZMod p) : ℕ :=
  1 + legendreAffineCount p lam

/-- Clean fiber-counting proof for `legendreAffineCount`. -/
lemma legendreAffineCount_eq_sum_fibers (p : ℕ) [NeZero p] (lam : ZMod p) :
    legendreAffineCount p lam =
      ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x * (x - 1) * (x - lam)).card := by
  unfold legendreAffineCount
  have h1 : (Finset.univ.filter fun xy : ZMod p × ZMod p =>
      xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - lam)).card =
      ∑ xy : ZMod p × ZMod p, if xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - lam) then 1 else 0 := by
    rw [Finset.card_filter]
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_filter]

/-- **Deuring's Point-Count Congruence (Silverman Ch. V Thm. 4.1)**:
for every odd prime `p` (`m = (p - 1) / 2`) and `λ ∈ 𝔽_p`,
`(#E_λ(𝔽_p) : ZMod p) = 1 - (-1)^m * H_p(λ)`. -/
theorem legendrePointCount_mod_p {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (lam : ZMod p) :
    (legendrePointCount p lam : ZMod p) =
      1 - (-1 : ZMod p) ^ ((p - 1) / 2) * (hassePoly p).eval lam := by
  have hp : p.Prime := Fact.out
  obtain ⟨h2m, hm_pos, _⟩ := odd_prime_half hp hp2
  set m := (p - 1) / 2
  set F : Polynomial (ZMod p) := (X * (X - 1) * (X - C lam)) ^ m
  have hdegF : F.natDegree ≤ 3 * m := by
    have d1 : (X - 1 : Polynomial (ZMod p)).natDegree ≤ 1 := by
      rw [← C_1, natDegree_X_sub_C]
    have d2 : (X - C lam : Polynomial (ZMod p)).natDegree ≤ 1 := by
      rw [natDegree_X_sub_C]
    have d3 : (X * (X - 1) * (X - C lam) : Polynomial (ZMod p)).natDegree ≤ 3 := by
      have h1 := natDegree_mul_le (p := (X * (X - 1) : Polynomial (ZMod p))) (q := X - C lam)
      have h2 := natDegree_mul_le (p := (X : Polynomial (ZMod p))) (q := X - 1)
      have dX : (X : Polynomial (ZMod p)).natDegree = 1 := natDegree_X
      omega
    calc F.natDegree ≤ m * (X * (X - 1) * (X - C lam)).natDegree := natDegree_pow_le
      _ ≤ m * 3 := Nat.mul_le_mul_left m d3
      _ = 3 * m := mul_comm m 3
  have haff : (legendreAffineCount p lam : ZMod p) = ∑ x : ZMod p, F.eval x := by
    rw [legendreAffineCount_eq_sum_fibers, Nat.cast_sum]
    have hterm : ∀ x : ZMod p,
        ((Finset.univ.filter fun y : ZMod p => y ^ 2 = x * (x - 1) * (x - lam)).card : ZMod p) =
          1 + F.eval x := by
      intro x
      rw [card_sq_eq_zmod hp2]
      simp [F, m]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, ZMod.natCast_self, zero_add]
  have hsum_eval : ∑ x : ZMod p, F.eval x = -F.coeff (p - 1) := by
    have hev : ∀ x : ZMod p, F.eval x = ∑ k ∈ range (3 * m + 1), F.coeff k * x ^ k := fun x =>
      eval_eq_sum_range' (Nat.lt_succ_of_le hdegF) x
    simp_rw [hev]
    rw [Finset.sum_comm]
    have hinner : ∀ k ∈ range (3 * m + 1),
        (∑ x : ZMod p, F.coeff k * x ^ k) =
          if k = p - 1 then -F.coeff (p - 1) else 0 := by
      intro k hk
      have hk_lt : k < 2 * (p - 1) := by
        have hk3 : k ≤ 3 * m := Nat.lt_succ_iff.mp (mem_range.mp hk)
        omega
      rw [← Finset.mul_sum, sum_pow_zmod hk_lt]
      split_ifs with hkp
      · subst hkp; ring
      · ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    have hmem : p - 1 ∈ range (3 * m + 1) := mem_range.mpr (by omega)
    simp [hmem]
  unfold legendrePointCount
  rw [Nat.cast_add, Nat.cast_one, haff, hsum_eval, coeff_legendre_pow_eq_hassePoly hp2 lam]
  ring

/-- **Supersingularity Criterion**: `p ∣ (#E_λ(𝔽_p) - 1) ↔ H_p(λ) = 0` in `ZMod p`. -/
theorem legendre_supersingular_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (lam : ZMod p) :
    p ∣ (legendrePointCount p lam - 1) ↔ (hassePoly p).eval lam = 0 := by
  have hsub : legendrePointCount p lam - 1 = legendreAffineCount p lam := by
    unfold legendrePointCount; omega
  rw [hsub, ← ZMod.natCast_eq_zero_iff]
  have hmod := legendrePointCount_mod_p hp2 lam
  unfold legendrePointCount at hmod
  rw [Nat.cast_add, Nat.cast_one] at hmod
  have haff : (legendreAffineCount p lam : ZMod p) =
      -((-1 : ZMod p) ^ ((p - 1) / 2) * (hassePoly p).eval lam) := by linear_combination hmod
  rw [haff, neg_eq_zero]
  have hsign : (-1 : ZMod p) ^ ((p - 1) / 2) ≠ 0 := pow_ne_zero _ (by simp)
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hsign, fun h => by rw [h, mul_zero]⟩

/-- Frobenius trace congruence: `t = p + 1 - #E_λ(𝔽_p) ≡ (-1)^m * H_p(λ) (mod p)`,
so `t ≡ 0 (mod p) ↔ H_p(λ) = 0`. -/
theorem frobenius_trace_mod_p {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (lam : ZMod p) :
    ((p + 1 - (legendrePointCount p lam : ℤ) : ℤ) : ZMod p) =
      (-1 : ZMod p) ^ ((p - 1) / 2) * (hassePoly p).eval lam := by
  have hmod := legendrePointCount_mod_p hp2 lam
  push_cast
  rw [ZMod.natCast_self, zero_add, hmod]
  ring

/-- Mathlib `WeierstrassCurve.Affine` model of the Legendre curve `y² = x(x - 1)(x - λ)`
(`y² = x³ - (1 + λ) x² + λ x`) over `ZMod p`. -/
def legendreCurve (p : ℕ) (lam : ZMod p) : WeierstrassCurve.Affine (ZMod p) where
  a₁ := 0
  a₂ := -(1 + lam)
  a₃ := 0
  a₄ := lam
  a₆ := 0

lemma legendreCurve_equation_iff (p : ℕ) (lam x y : ZMod p) :
    (legendreCurve p lam).Equation x y ↔ y ^ 2 = x * (x - 1) * (x - lam) := by
  simp only [legendreCurve, WeierstrassCurve.Affine.equation_iff]
  constructor <;> intro h <;> linear_combination h

/-- Every affine solution on `E_λ` is nonsingular when `p ≠ 2`, `λ ≠ 0`, `λ ≠ 1`. -/
theorem legendreCurve_nonsingular {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {lam : ZMod p}
    (h0 : lam ≠ 0) (h1 : lam ≠ 1) {x y : ZMod p}
    (heq : y ^ 2 = x * (x - 1) * (x - lam)) :
    (legendreCurve p lam).Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨(legendreCurve_equation_iff p lam x y).mpr heq, ?_⟩
  simp only [legendreCurve]
  by_contra h
  push Not at h
  obtain ⟨hx0, hy0⟩ := h
  have h2y : (2 : ZMod p) * y = 0 := by
    simp only [zero_mul, sub_zero] at hy0
    linear_combination hy0
  have hy_zero : y = 0 := (mul_eq_zero.mp h2y).resolve_left (two_ne_zero_zmod hp2)
  have hderiv : 3 * x ^ 2 - 2 * (1 + lam) * x + lam = 0 := by
    simp only [zero_mul] at hx0
    linear_combination -hx0
  rw [hy_zero] at heq
  have hcub : x * (x - 1) * (x - lam) = 0 := by linear_combination -heq
  rcases mul_eq_zero.mp hcub with h01 | hxl
  · rcases mul_eq_zero.mp h01 with rfl | hx1
    · apply h0; linear_combination hderiv
    · have hx1' : x = 1 := sub_eq_zero.mp hx1
      rw [hx1'] at hderiv
      apply h1
      linear_combination -hderiv
  · have hxl' : x = lam := sub_eq_zero.mp hxl
    rw [hxl'] at hderiv
    have hfac : lam * (lam - 1) = 0 := by linear_combination hderiv
    exact (mul_eq_zero.mp hfac).elim h0 (fun hl1 => h1 (sub_eq_zero.mp hl1))

/-- Exact cardinality bridge: `Nat.card (legendreCurve p lam).Point = legendrePointCount p lam`
for every `λ ≠ 0, 1` over `ZMod p`. -/
theorem legendre_mathlib_card_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {lam : ZMod p}
    (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    Nat.card (legendreCurve p lam).Point = legendrePointCount p lam := by
  let S : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - lam)
  let e : (legendreCurve p lam).Point ≃ Option S :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨(x, y), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (legendreCurve_equation_iff p lam x y).mp h.1⟩⟩
      invFun := fun o => match o with
        | none => .zero
        | some ⟨⟨x, y⟩, hs⟩ =>
            .some x y (legendreCurve_nonsingular hp2 h0 h1 (Finset.mem_filter.mp hs).2)
      left_inv := fun P => by cases P <;> rfl
      right_inv := fun o => by
        cases o with
        | none => rfl
        | some s => rcases s with ⟨⟨x, y⟩, hs⟩; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
  unfold legendrePointCount legendreAffineCount
  dsimp only [S]
  omega

/-! ### Part 3: Picard-Fuchs Differential Equation and Separability (No Repeated Roots) -/

/-- **Picard-Fuchs Differential Equation** for Deuring's Hasse polynomial `H_p(T)` in `(ZMod p)[T]`:
`4 * T * (1 - T) * H_p''(T) + 4 * (1 - 2 * T) * H_p'(T) - H_p(T) = 0`. -/
theorem picard_fuchs_ode {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    4 * X * (1 - X) * derivative (derivative (hassePoly p)) +
      4 * (1 - 2 * X) * derivative (hassePoly p) - hassePoly p = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨h2m, _, _⟩ := odd_prime_half hp hp2
  set m := (p - 1) / 2
  set H := hassePoly p
  have h2m_mod : (2 * (m : ZMod p)) = -1 := by
    have h1 : ((2 * m : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by rw [h2m]
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, Nat.cast_one,
      zero_sub] at h1
    exact h1
  ext k
  rw [coeff_zero]
  -- Expand 4*X*(1-X)*H'' + 4*(1-2*X)*H' - H into monomials multiplied by H, H', H''
  have hrew : 4 * X * (1 - X) * derivative (derivative H) +
      4 * (1 - 2 * X) * derivative H - H =
      4 * (X * derivative (derivative H)) - 4 * (X ^ 2 * derivative (derivative H)) +
      4 * derivative H - 8 * (X * derivative H) - H := by ring
  rw [hrew]
  -- Compute coefficients of H, H', H'' cleanly at k
  have hc_dH : (derivative H).coeff k = (k + 1 : ZMod p) * H.coeff (k + 1) := by
    rw [coeff_derivative]; ring
  have hc_X_dH : (X * derivative H).coeff k = (k : ZMod p) * H.coeff k := by
    cases k with
    | zero => simp
    | succ j =>
      rw [coeff_X_mul, coeff_derivative]
      push_cast; ring
  have hc_X_ddH : (X * derivative (derivative H)).coeff k =
      (k : ZMod p) * (k + 1 : ZMod p) * H.coeff (k + 1) := by
    cases k with
    | zero => simp
    | succ j =>
      rw [coeff_X_mul, coeff_derivative, coeff_derivative]
      push_cast; ring
  have hc_X2_ddH : (X ^ 2 * derivative (derivative H)).coeff k =
      (k : ZMod p) * ((k : ZMod p) - 1) * H.coeff k := by
    cases k with
    | zero => simp
    | succ j =>
      cases j with
      | zero => simp [coeff_X_pow_mul']
      | succ i =>
        rw [coeff_X_pow_mul, coeff_derivative, coeff_derivative]
        push_cast; ring
  simp only [coeff_sub, coeff_add, coeff_ofNat_mul]
  rw [hc_X_ddH, hc_X2_ddH, hc_dH, hc_X_dH]
  have hcomb :
      4 * ((k : ZMod p) * ((k : ZMod p) + 1) * H.coeff (k + 1)) -
        4 * ((k : ZMod p) * ((k : ZMod p) - 1) * H.coeff k) +
        4 * (((k : ZMod p) + 1) * H.coeff (k + 1)) -
        8 * ((k : ZMod p) * H.coeff k) - H.coeff k =
      4 * (((k : ZMod p) + 1) ^ 2 * H.coeff (k + 1)) - (2 * (k : ZMod p) + 1) ^ 2 * H.coeff k := by
    ring
  rw [hcomb]
  change 4 * (((k : ZMod p) + 1) ^ 2 * (hassePoly p).coeff (k + 1)) -
      (2 * (k : ZMod p) + 1) ^ 2 * (hassePoly p).coeff k = 0
  rw [hassePoly_coeff_eq_choose, hassePoly_coeff_eq_choose]
  by_cases hkm : k ≤ m
  · have hbin : (k + 1) * Nat.choose m (k + 1) = (m - k) * Nat.choose m k := by
      have h := Nat.choose_succ_right_eq m k
      linarith
    have hbinZ : ((k + 1 : ℕ) : ZMod p) * (Nat.choose m (k + 1) : ZMod p) =
        ((m - k : ℕ) : ZMod p) * (Nat.choose m k : ZMod p) := by
      have h := congrArg (Nat.cast (R := ZMod p)) hbin
      simpa [Nat.cast_mul] using h
    rw [Nat.cast_sub hkm, Nat.cast_add, Nat.cast_one] at hbinZ
    have hsq : 4 * (((k : ZMod p) + 1) ^ 2 * ((Nat.choose m (k + 1) : ZMod p) ^ 2)) =
        (2 * ((m : ZMod p) - (k : ZMod p))) ^ 2 * ((Nat.choose m k : ZMod p) ^ 2) := by
      calc 4 * (((k : ZMod p) + 1) ^ 2 * ((Nat.choose m (k + 1) : ZMod p) ^ 2))
          = (2 * (((k : ZMod p) + 1) * (Nat.choose m (k + 1) : ZMod p))) ^ 2 := by ring
        _ = (2 * (((m : ZMod p) - (k : ZMod p)) * (Nat.choose m k : ZMod p))) ^ 2 := by
              rw [hbinZ]
        _ = (2 * ((m : ZMod p) - (k : ZMod p))) ^ 2 * ((Nat.choose m k : ZMod p) ^ 2) := by ring
    push_cast
    change 4 * (((k : ZMod p) + 1) ^ 2 * ((Nat.choose m (k + 1) : ZMod p) ^ 2)) -
        (2 * (k : ZMod p) + 1) ^ 2 * ((Nat.choose m k : ZMod p) ^ 2) = 0
    rw [hsq]
    have hlin : 2 * ((m : ZMod p) - (k : ZMod p)) = -(2 * (k : ZMod p) + 1) := by
      linear_combination h2m_mod
    rw [hlin]; ring
  · have hgt1 : (p - 1) / 2 < k := Nat.lt_of_not_ge hkm
    have hgt2 : (p - 1) / 2 < k + 1 := Nat.lt_succ_of_lt hgt1
    rw [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2]
    simp

/-- Iterated `n`-th derivative of the Picard-Fuchs ODE for `H_p(T)`:
`4 * T * (1 - T) * H^{(n+2)} + 4 * (n + 1) * (1 - 2 * T) * H^{(n+1)} - (2 n + 1)² * H^{(n)} = 0`. -/
theorem picard_fuchs_iter {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    4 * X * (1 - X) * derivative^[n + 2] (hassePoly p) +
      4 * ((n + 1 : ℕ) : Polynomial (ZMod p)) * (1 - 2 * X) * derivative^[n + 1] (hassePoly p) -
      (((2 * n + 1) ^ 2 : ℕ) : Polynomial (ZMod p)) * derivative^[n] (hassePoly p) = 0 := by
  induction n with
  | zero =>
    simpa [Function.iterate_succ_apply'] using picard_fuchs_ode hp2
  | succ k ih =>
    have hd := congrArg derivative ih
    rw [derivative_zero] at hd
    have hstep1 : derivative (derivative^[k] (hassePoly p)) = derivative^[k + 1] (hassePoly p) :=
      (Function.iterate_succ_apply' derivative k (hassePoly p)).symm
    have hstep2 : derivative (derivative^[k + 1] (hassePoly p)) = derivative^[k + 2] (hassePoly p) :=
      (Function.iterate_succ_apply' derivative (k + 1) (hassePoly p)).symm
    have hstep3 : derivative (derivative^[k + 2] (hassePoly p)) = derivative^[k + 3] (hassePoly p) :=
      (Function.iterate_succ_apply' derivative (k + 2) (hassePoly p)).symm
    have hpoly1 : derivative (4 * X * (1 - X) : Polynomial (ZMod p)) = 4 * (1 - 2 * X) := by
      simp [derivative_mul, derivative_sub, derivative_X, derivative_one]; ring
    have hpoly2 : derivative (4 * ((k + 1 : ℕ) : Polynomial (ZMod p)) * (1 - 2 * X)) =
        -8 * ((k + 1 : ℕ) : Polynomial (ZMod p)) := by
      simp [derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_natCast]; ring
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_natCast, zero_mul,
      zero_add, hpoly1, hpoly2, hstep1, hstep2, hstep3] at hd
    push_cast at hd ⊢
    linear_combination hd

/-- The `m`-th formal derivative of a monic degree-`m` polynomial is the constant `C (m! : R)`. -/
lemma iterate_derivative_monic {R : Type*} [CommRing R] (f : Polynomial R) (m : ℕ)
    (hdeg : f.natDegree = m) (hmon : f.Monic) :
    derivative^[m] f = C (m.factorial : R) := by
  ext k
  rw [coeff_iterate_derivative, coeff_C]
  split_ifs with hk
  · subst hk
    rw [zero_add, ← hdeg, ← leadingCoeff, hmon.leadingCoeff, Nat.descFactorial_self,
      nsmul_eq_mul, mul_one]
  · have hgt : f.natDegree < k + m := by omega
    rw [coeff_eq_zero_of_natDegree_lt hgt, smul_zero]

/-- **Simple Roots Over Any Field Extension**: for every field `K`, ring hom `f : ZMod p →+* K`,
and `α : K`, `H_p` and `H_p'` do not vanish simultaneously at `α`. -/
theorem hassePoly_no_repeated_root {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] (f : ZMod p →+* K) (α : K) :
    ¬ (((hassePoly p).map f).eval α = 0 ∧ (derivative ((hassePoly p).map f)).eval α = 0) := by
  rintro ⟨h0, h1⟩
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, hm_lt⟩ := odd_prime_half hp hp2
  set m := (p - 1) / 2
  -- α ≠ 0 since H_p(0) = 1
  have hα0 : α ≠ 0 := by
    intro rfl
    have hev : ((hassePoly p).map f).eval 0 = f ((hassePoly p).eval 0) := by
      rw [← map_zero f, eval_map_apply]
    rw [hassePoly_eval_zero, map_one] at hev
    rw [hev] at h0
    exact one_ne_zero h0
  -- α ≠ 1 since H_p(1) ≠ 0 in ZMod p
  have hα1 : α ≠ 1 := by
    intro rfl
    have hev : ((hassePoly p).map f).eval 1 = f ((hassePoly p).eval 1) := by
      rw [← map_one f, eval_map_apply]
    rw [hev] at h0
    exact hassePoly_eval_one_ne_zero hp2 (f.injective (by simpa using h0))
  -- 4 ≠ 0 in K since 4 ≠ 0 in ZMod p
  have h4K : (4 : K) ≠ 0 := by
    intro h4
    exact four_ne_zero_zmod hp2 (f.injective (by rw [map_ofNat, map_zero]; exact h4))
  -- By strong induction on n, (derivative^[n] H_p).map f vanishes at α for all n
  have hall : ∀ n : ℕ, ((derivative^[n] (hassePoly p)).map f).eval α = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => exact h0
      | 1 => simpa [derivative_map] using h1
      | k + 2 =>
        have hode := picard_fuchs_iter hp2 k
        have hmap := congrArg (fun g => (g.map f).eval α) hode
        simp only [Polynomial.map_zero, eval_zero, Polynomial.map_sub, Polynomial.map_add,
          Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_one,
          Polynomial.map_natCast, eval_sub, eval_add, eval_mul, eval_ofNat, eval_X,
          eval_one, eval_natCast] at hmap
        have ih0 := ih k (by omega)
        have ih1 := ih (k + 1) (by omega)
        rw [ih0, ih1, mul_zero, mul_zero, add_zero, sub_zero] at hmap
        have hfac_ne : (4 : K) * α * (1 - α) ≠ 0 :=
          mul_ne_zero (mul_ne_zero h4K hα0) (sub_ne_zero.mpr (Ne.symm hα1))
        exact (mul_eq_zero.mp hmap).resolve_left hfac_ne
  -- Contradiction at n = m: derivative^[m] H_p = C (m!) ≠ 0 since m < p
  have hm_eval := hall m
  rw [iterate_derivative_monic (hassePoly p) m hassePoly_natDegree hassePoly_monic] at hm_eval
  simp only [Polynomial.map_C, eval_C] at hm_eval
  have hmfac_ne : ((m.factorial : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : p ∣ m.factorial := (ZMod.natCast_eq_zero_iff _ p).mp hz
    have hle : p ≤ m := (hp.dvd_factorial).mp hdvd
    omega
  exact hmfac_ne (f.injective (by simpa using hm_eval))

/-- **Separability of Deuring's Hasse Invariant**: `H_p(T)` is separable over `ZMod p`
for every odd prime `p`. -/
theorem hassePoly_separable {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (hassePoly p).Separable := by
  rw [Polynomial.Separable]
  by_contra hnc
  set H := hassePoly p
  set d := EuclideanDomain.gcd H (derivative H)
  have hd_dvd_H : d ∣ H := EuclideanDomain.gcd_dvd_left H (derivative H)
  have hd_dvd_dH : d ∣ derivative H := EuclideanDomain.gcd_dvd_right H (derivative H)
  have hH_ne : H ≠ 0 := hassePoly_monic.ne_zero
  have hd_ne : d ≠ 0 := fun h0 => hH_ne (by rwa [h0, zero_dvd_iff] at hd_dvd_H)
  have hd_not_unit : ¬ IsUnit d := by
    intro hu
    apply hnc
    let uinv : Polynomial (ZMod p) := ↑(hu.unit⁻¹)
    refine ⟨EuclideanDomain.gcdA H (derivative H) * uinv,
            EuclideanDomain.gcdB H (derivative H) * uinv, ?_⟩
    have hbez : d = H * EuclideanDomain.gcdA H (derivative H) +
        derivative H * EuclideanDomain.gcdB H (derivative H) :=
      EuclideanDomain.gcd_eq_gcd_ab H (derivative H)
    have hinv : d * uinv = 1 := by
      have : (hu.unit : Polynomial (ZMod p)) * uinv = 1 := by
        dsimp only [uinv]; exact_mod_cast Units.mul_inv hu.unit
      simpa [hu.unit_spec] using this
    calc EuclideanDomain.gcdA H (derivative H) * uinv * H +
          EuclideanDomain.gcdB H (derivative H) * uinv * derivative H
        = (H * EuclideanDomain.gcdA H (derivative H) +
            derivative H * EuclideanDomain.gcdB H (derivative H)) * uinv := by ring
      _ = d * uinv := by rw [← hbez]
      _ = 1 := hinv
  have hd_deg : d.degree ≠ 0 := fun h0 => hd_not_unit (Polynomial.isUnit_iff_degree_eq_zero.mpr h0)
  let K := AlgebraicClosure (ZMod p)
  let f : ZMod p →+* K := algebraMap (ZMod p) K
  have hmap_deg : (d.map f).degree ≠ 0 := by
    rwa [Polynomial.degree_map_eq_of_injective f.injective]
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (d.map f) hmap_deg
  have h0 : (H.map f).eval α = 0 := by
    obtain ⟨q, hq⟩ := hd_dvd_H
    rw [hq, Polynomial.map_mul, eval_mul, hα, zero_mul]
  have h1 : (derivative (H.map f)).eval α = 0 := by
    obtain ⟨q, hq⟩ := hd_dvd_dH
    rw [derivative_map, hq, Polynomial.map_mul, eval_mul, hα, zero_mul]
  exact hassePoly_no_repeated_root hp2 f α ⟨h0, h1⟩

end

end DeuringHasse
