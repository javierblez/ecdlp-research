import Mathlib

/-!
# Liouville's Diophantine Approximation Theorem (1844) & Transcendence of Liouville Numbers

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `liouville_diophantine_bound`: For every polynomial `P : ℤ[X]` with real root `α` (`aeval α P = 0`)
   and degree `d = P.natDegree`, there exists an explicit `c > 0` such that for every rational `p / q`
   (`p : ℤ`, `q : ℕ`, `0 < q`) with `aeval ((p : ℝ) / q) P ≠ 0`,
   `c / (q : ℝ)^d ≤ |α - (p : ℝ) / q|`
   (proved completely from scratch via integer denominator clearing + algebraic polynomial Lipschitz bound).
2. `liouville_implies_transcendental`: Every Liouville number `x : ℝ` (`Liouville x`) is
   transcendental over `ℤ` (`Transcendental ℤ x`), proved directly from `liouville_diophantine_bound`
   and finite root isolation.
3. `liouville_constant_transcendental`: For every integer base `m ≥ 2` (in particular base `10`,
   Liouville's constant `∑_{n=0}^∞ 10^{-n!}`), `liouvilleNumber (m : ℝ)` is transcendental over `ℤ`.
-/

namespace LiouvilleTranscendence

open Polynomial Finset

private lemma pow_sub_pow_abs_le (x y R : ℝ) (hR1 : 1 ≤ R) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    ∀ k : ℕ, |x ^ k - y ^ k| ≤ (k : ℝ) * R ^ k * |x - y| := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hR0 : 0 ≤ R := le_trans zero_le_one hR1
    have hRk : 0 ≤ R ^ k := pow_nonneg hR0 k
    have hRk_le : R ^ k ≤ R ^ (k + 1) := by
      rw [pow_succ]
      nlinarith
    have hsplit : x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) := by ring
    calc
      |x ^ (k + 1) - y ^ (k + 1)|
          = |(x - y) * x ^ k + y * (x ^ k - y ^ k)| := by rw [hsplit]
      _ ≤ |(x - y) * x ^ k| + |y * (x ^ k - y ^ k)| := abs_add_le _ _
      _ = |x - y| * |x| ^ k + |y| * |x ^ k - y ^ k| := by rw [abs_mul, abs_mul, abs_pow]
      _ ≤ |x - y| * R ^ k + R * ((k : ℝ) * R ^ k * |x - y|) := by
            have h1 : |x - y| * |x| ^ k ≤ |x - y| * R ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx k) (abs_nonneg _)
            have h2 : |y| * |x ^ k - y ^ k| ≤ R * ((k : ℝ) * R ^ k * |x - y|) :=
              mul_le_mul hy ih (abs_nonneg _) hR0
            linarith
      _ = (R ^ k + (k : ℝ) * R ^ (k + 1)) * |x - y| := by rw [pow_succ]; ring
      _ ≤ (R ^ (k + 1) + (k : ℝ) * R ^ (k + 1)) * |x - y| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            linarith
      _ = ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) * |x - y| := by push_cast; ring

private lemma aeval_eq_sum_range (P : ℤ[X]) (x : ℝ) :
    Polynomial.aeval x P = ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k : ℝ) * x ^ k := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

private lemma denominator_clear_ge_one (P : ℤ[X]) (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hne : Polynomial.aeval ((p : ℝ) / (q : ℝ)) P ≠ 0) :
    1 / (q : ℝ) ^ P.natDegree ≤ |Polynomial.aeval ((p : ℝ) / (q : ℝ)) P| := by
  set d := P.natDegree
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqd_pos : (0 : ℝ) < (q : ℝ) ^ d := pow_pos hqR d
  let N : ℤ := ∑ k ∈ Finset.range (d + 1), P.coeff k * p ^ k * (q : ℤ) ^ (d - k)
  have hclear : (q : ℝ) ^ d * Polynomial.aeval ((p : ℝ) / (q : ℝ)) P = (N : ℝ) := by
    rw [aeval_eq_sum_range, Finset.mul_sum]
    push_cast [N]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hq_split : (q : ℝ) ^ d = (q : ℝ) ^ k * (q : ℝ) ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkd]
    have hqk_ne : (q : ℝ) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hqR)
    rw [div_pow, hq_split]
    field_simp [hqk_ne]
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hprod : (q : ℝ) ^ d * Polynomial.aeval ((p : ℝ) / (q : ℝ)) P = 0 := by
      rw [hclear, hN0, Int.cast_zero]
    rcases mul_eq_zero.mp hprod with hq0 | hp0
    · exact ne_of_gt hqd_pos hq0
    · exact hne hp0
  have hN_abs : (1 : ℝ) ≤ |(N : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
    exact_mod_cast h1
  have hmul : (1 : ℝ) ≤ (q : ℝ) ^ d * |Polynomial.aeval ((p : ℝ) / (q : ℝ)) P| := by
    calc
      (1 : ℝ) ≤ |(N : ℝ)| := hN_abs
      _ = |(q : ℝ) ^ d * Polynomial.aeval ((p : ℝ) / (q : ℝ)) P| := by rw [hclear]
      _ = (q : ℝ) ^ d * |Polynomial.aeval ((p : ℝ) / (q : ℝ)) P| := by
            rw [abs_mul, abs_of_pos hqd_pos]
  rw [div_le_iff₀ hqd_pos]
  linarith

/-- **Liouville's Diophantine Approximation Theorem (1844)**:
    For every integer polynomial `P : ℤ[X]` with real root `α` (`aeval α P = 0`) and degree `d = P.natDegree`,
    there exists `c > 0` such that for all `p : ℤ` and `q : ℕ` (`0 < q`) with `aeval (p / q) P ≠ 0`,
    `c / (q : ℝ)^d ≤ |α - (p : ℝ) / q|`. -/
theorem liouville_diophantine_bound (P : ℤ[X]) (α : ℝ) (hroot : Polynomial.aeval α P = 0) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℤ) (q : ℕ), 0 < q → Polynomial.aeval ((p : ℝ) / (q : ℝ)) P ≠ 0 →
        c / (q : ℝ) ^ P.natDegree ≤ |α - (p : ℝ) / (q : ℝ)| := by
  set d := P.natDegree
  set R : ℝ := |α| + 1
  have hR1 : 1 ≤ R := by linarith [abs_nonneg α]
  have hαR : |α| ≤ R := by linarith
  let M : ℝ := 1 + ∑ k ∈ Finset.range (d + 1), |(P.coeff k : ℝ)| * (k : ℝ) * R ^ k
  have hM_ge_one : 1 ≤ M := by
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (d + 1), |(P.coeff k : ℝ)| * (k : ℝ) * R ^ k :=
      Finset.sum_nonneg fun k _ => by positivity
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  refine ⟨1 / M, div_pos zero_lt_one hM_pos, fun p q hq hne => ?_⟩
  have hqR_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqd_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ d := one_le_pow₀ hqR_ge1
  have hqd_pos : (0 : ℝ) < (q : ℝ) ^ d := lt_of_lt_of_le zero_lt_one hqd_ge1
  set x : ℝ := (p : ℝ) / (q : ℝ)
  by_cases hfar : 1 ≤ |α - x|
  · have hc_le1 : 1 / M ≤ 1 := by
      rw [div_le_one hM_pos]
      exact hM_ge_one
    have hdiv_le1 : (1 / M) / (q : ℝ) ^ d ≤ 1 := by
      rw [div_le_one hqd_pos]
      exact le_trans hc_le1 hqd_ge1
    exact le_trans hdiv_le1 hfar
  · push Not at hfar
    have hxR : |x| ≤ R := by
      have h1 : |x| - |α| ≤ |x - α| := abs_sub_abs_le_abs_sub x α
      rw [abs_sub_comm] at h1
      linarith
    have hlip : |Polynomial.aeval x P| ≤ M * |α - x| := by
      have hdiff : Polynomial.aeval x P =
          ∑ k ∈ Finset.range (d + 1), (P.coeff k : ℝ) * (x ^ k - α ^ k) := by
        have hsub : Polynomial.aeval x P = Polynomial.aeval x P - Polynomial.aeval α P := by
          rw [hroot, sub_zero]
        rw [hsub, aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hdiff]
      calc
        |∑ k ∈ Finset.range (d + 1), (P.coeff k : ℝ) * (x ^ k - α ^ k)|
            ≤ ∑ k ∈ Finset.range (d + 1), |(P.coeff k : ℝ) * (x ^ k - α ^ k)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (d + 1), |(P.coeff k : ℝ)| * ((k : ℝ) * R ^ k * |α - x|) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              simpa only [abs_sub_comm x α] using pow_sub_pow_abs_le x α R hR1 hxR hαR k
        _ = (∑ k ∈ Finset.range (d + 1), |(P.coeff k : ℝ)| * (k : ℝ) * R ^ k) * |α - x| := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ M * |α - x| := by
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              dsimp only [M]
              linarith
    have hlow : 1 / (q : ℝ) ^ d ≤ |Polynomial.aeval x P| :=
      denominator_clear_ge_one P p q hq hne
    have hcomb : 1 / (q : ℝ) ^ d ≤ M * |α - x| := le_trans hlow hlip
    rw [div_div, mul_comm M ((q : ℝ) ^ d)]
    rw [div_le_iff₀ (mul_pos hqd_pos hM_pos)]
    have h1 : 1 ≤ M * |α - x| * (q : ℝ) ^ d := (div_le_iff₀ hqd_pos).mp hcomb
    linarith

/-- **Liouville's Transcendence Theorem (1844)**:
    Every Liouville real number `x` is transcendental over `ℤ`, deduced directly from
    `liouville_diophantine_bound` and finite root isolation of nonzero real polynomials. -/
theorem liouville_implies_transcendental (x : ℝ) (hx : Liouville x) :
    Transcendental ℤ x := by
  intro halg
  rcases halg with ⟨P, hP_ne, hroot⟩
  obtain ⟨c, hc_pos, hbound⟩ := liouville_diophantine_bound P x hroot
  -- Isolate x from all other real roots of P_ℝ = P.map (algebraMap ℤ ℝ)
  let PR : ℝ[X] := P.map (algebraMap ℤ ℝ)
  have hPR_ne : PR ≠ 0 := by
    intro h0
    apply hP_ne
    ext k
    have hk : PR.coeff k = 0 := by rw [h0]; rfl
    rw [Polynomial.coeff_map] at hk
    exact Int.cast_eq_zero.mp hk
  let otherRoots : Finset ℝ := PR.roots.toFinset.erase x
  have hex_delta : ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ otherRoots, δ ≤ |x - r| := by
    by_cases hne : otherRoots.Nonempty
    · obtain ⟨r₀, hr₀, hr₀_min⟩ :=
        Finset.exists_min_image otherRoots (fun r => |x - r|) hne
      have hne_x : x ≠ r₀ := (Finset.mem_erase.mp hr₀).1.symm
      exact ⟨|x - r₀|, abs_pos.mpr (sub_ne_zero.mpr hne_x), hr₀_min⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun r hr => by rw [hne] at hr; exact (Finset.notMem_empty r hr).elim⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hex_delta
  set m : ℝ := min c δ
  have hm_pos : 0 < m := lt_min hc_pos hδ_pos
  -- Choose k : ℕ so that 1 / 2^k < m
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / m)
  have h2k_gt : 1 / m < (2 : ℝ) ^ k := by
    have hlt_pow : (k : ℝ) < (2 : ℝ) ^ k := by
      exact_mod_cast Nat.lt_two_pow_self (n := k)
    linarith
  have h2k_inv : (1 : ℝ) / (2 : ℝ) ^ k < m := by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [div_lt_iff₀ h2k_pos]
    have h1 := (div_lt_iff₀ hm_pos).mp h2k_gt
    linarith
  -- Apply Liouville condition at exponent n = P.natDegree + k
  obtain ⟨a, b, hb_gt1, hx_ne, happrox⟩ := hx (P.natDegree + k)
  have hb_pos_int : 0 < b := by omega
  let q : ℕ := b.toNat
  have hq_cast : (q : ℤ) = b := Int.toNat_of_nonneg (le_of_lt hb_pos_int)
  have hqR_cast : (q : ℝ) = (b : ℝ) := by exact_mod_cast hq_cast
  have hq_ge2 : 2 ≤ q := by omega
  have hq_pos : 0 < q := by omega
  have hqR_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge2
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hqd_pos : (0 : ℝ) < (q : ℝ) ^ P.natDegree := pow_pos hqR_pos _
  have hqk_ge : (2 : ℝ) ^ k ≤ (q : ℝ) ^ k := pow_le_pow_left₀ zero_le_two hqR_ge2 k
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hqR_pos _
  have hinv_qk : (1 : ℝ) / (q : ℝ) ^ k < m := by
    have hle : (1 : ℝ) / (q : ℝ) ^ k ≤ (1 : ℝ) / (2 : ℝ) ^ k :=
      one_div_le_one_div_of_le (by positivity) hqk_ge
    exact lt_of_le_of_lt hle h2k_inv
  have happrox_q : |x - (a : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) ^ P.natDegree * (q : ℝ) ^ k) := by
    simpa only [hqR_cast, pow_add] using happrox
  have hlt_m_div : |x - (a : ℝ) / (q : ℝ)| < m / (q : ℝ) ^ P.natDegree := by
    calc
      |x - (a : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) ^ P.natDegree * (q : ℝ) ^ k) := happrox_q
      _ = (1 / (q : ℝ) ^ k) / (q : ℝ) ^ P.natDegree := by ring
      _ < m / (q : ℝ) ^ P.natDegree := div_lt_div_of_pos_right hinv_qk hqd_pos
  have hlt_c : |x - (a : ℝ) / (q : ℝ)| < c / (q : ℝ) ^ P.natDegree :=
    lt_of_lt_of_le hlt_m_div (div_le_div_of_nonneg_right (min_le_left c δ) (le_of_lt hqd_pos))
  have hlt_delta : |x - (a : ℝ) / (q : ℝ)| < δ := by
    have hqd_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ P.natDegree := one_le_pow₀ (by linarith)
    have h1 : m / (q : ℝ) ^ P.natDegree ≤ m := div_le_self (le_of_lt hm_pos) hqd_ge1
    exact lt_of_lt_of_le (lt_of_lt_of_le hlt_m_div h1) (min_le_right c δ)
  -- Show aeval (a / q) P ≠ 0 because a / q ≠ x and |x - a / q| < δ
  have haeval_ne : Polynomial.aeval ((a : ℝ) / (q : ℝ)) P ≠ 0 := by
    intro hzero
    have hPR_root : ((a : ℝ) / (q : ℝ)) ∈ PR.roots := by
      rw [Polynomial.mem_roots hPR_ne, Polynomial.IsRoot.def]
      simpa only [PR, Polynomial.aeval_def, Polynomial.eval_map] using hzero
    have hne_x' : (a : ℝ) / (q : ℝ) ≠ x := by
      rw [hqR_cast]
      exact hx_ne.symm
    have hmem_other : ((a : ℝ) / (q : ℝ)) ∈ otherRoots :=
      Finset.mem_erase.mpr ⟨hne_x', Multiset.mem_toFinset.mpr hPR_root⟩
    linarith [hδ_le ((a : ℝ) / (q : ℝ)) hmem_other]
  linarith [hbound a q hq_pos haeval_ne]

/-- **Transcendence of Liouville's Constant (1844)**:
    For every integer base `m ≥ 2` (in particular base `10`, Liouville's constant `∑_{n=0}^∞ 10^{-n!}`),
    `liouvilleNumber (m : ℝ)` is transcendental over `ℤ`. -/
theorem liouville_constant_transcendental :
    (∀ m : ℕ, 2 ≤ m → Transcendental ℤ (liouvilleNumber (m : ℝ))) ∧
    Transcendental ℤ (liouvilleNumber (10 : ℝ)) := by
  have hall : ∀ m : ℕ, 2 ≤ m → Transcendental ℤ (liouvilleNumber (m : ℝ)) :=
    fun m hm => liouville_implies_transcendental (liouvilleNumber (m : ℝ))
      (liouville_liouvilleNumber (m := m) (by omega))
  exact ⟨hall, by simpa using hall 10 (by omega)⟩

end LiouvilleTranscendence
