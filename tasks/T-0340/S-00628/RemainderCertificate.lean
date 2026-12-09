import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Universal monic remainder ideals over any field

The companion polynomials, Artinian and regular-sequence proofs are from
@o3zone, S-00609 and S-00624. The Gaussian identities and abstract exact
sequence computations are from @o3zone, S-00622. The assembly by @koblitz-lead
constructs the actual weighted quotient pieces, proves exactness and
specializes the series and boundary statements to these ideals.
-/

/-!
# Coefficient-ideal identities for a monic companion step

The ring-theoretic cancellation argument is independent of the coefficient field.
The regularity needed to specialize it to the universal remainder family is an
explicit hypothesis in the abstract lemmas below.
-/

namespace WeightedRemainder

open Polynomial

variable {R : Type*} [CommRing R]

def coefficientIdeal {ι : Type*} (coefficients : ι → R) : Ideal R :=
  Ideal.span (Set.range coefficients)

theorem coefficient_mem {ι : Type*} (coefficients : ι → R) (i : ι) :
    coefficients i ∈ coefficientIdeal coefficients :=
  Ideal.subset_span ⟨i, rfl⟩

theorem coefficientIdeal_fin_zero {n : ℕ} (a : Fin (n + 1) → R) :
    coefficientIdeal a = coefficientIdeal (fun i : Fin n => a i.succ) ⊔ Ideal.span {a 0} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Fin.cases (motive := fun i =>
      a i ∈ coefficientIdeal (fun j : Fin n => a j.succ) ⊔ Ideal.span {a 0}) _ _ i
    · exact Submodule.mem_sup_right (Ideal.subset_span (by simp))
    · intro j
      exact Submodule.mem_sup_left (coefficient_mem (fun j : Fin n => a j.succ) j)
  · apply sup_le
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact coefficient_mem a i.succ
    · apply Ideal.span_le.mpr
      intro x hx
      obtain rfl : x = a 0 := hx
      exact coefficient_mem a 0

theorem coefficientIdeal_fin_last {n : ℕ} (a : Fin (n + 1) → R) :
    coefficientIdeal a =
      coefficientIdeal (fun i : Fin n => a i.castSucc) ⊔ Ideal.span {a (Fin.last n)} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Fin.lastCases (motive := fun i =>
      a i ∈ coefficientIdeal (fun j : Fin n => a j.castSucc) ⊔ Ideal.span {a (Fin.last n)}) _ _ i
    · exact Submodule.mem_sup_right (Ideal.subset_span (by simp))
    · intro j
      exact Submodule.mem_sup_left (coefficient_mem (fun j : Fin n => a j.castSucc) j)
  · apply sup_le
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact coefficient_mem a i.castSucc
    · apply Ideal.span_le.mpr
      intro x hx
      obtain rfl : x = a (Fin.last n) := hx
      exact coefficient_mem a (Fin.last n)

def companionTail {ι : Type*} (previous multiplier : ι → R) (last : R) (i : ι) : R :=
  previous i + multiplier i * last

theorem companion_tail_adjoin {ι : Type*} (previous multiplier : ι → R) (last : R) :
    coefficientIdeal (companionTail previous multiplier last) ⊔ Ideal.span {last} =
      coefficientIdeal previous ⊔ Ideal.span {last} := by
  have hl (J : Ideal R) : last ∈ J ⊔ Ideal.span {last} :=
    Submodule.mem_sup_right (Ideal.subset_span (by simp))
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.add_mem _ (Submodule.mem_sup_left (coefficient_mem previous i))
      (Ideal.mul_mem_left _ _ (hl _))
  · refine sup_le ?_ le_sup_right
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have h := Ideal.sub_mem _
      (show companionTail previous multiplier last i ∈
        coefficientIdeal (companionTail previous multiplier last) ⊔ Ideal.span {last} from
        Submodule.mem_sup_left (coefficient_mem _ i))
      (Ideal.mul_mem_left _ (multiplier i) (hl (coefficientIdeal
        (companionTail previous multiplier last))))
    simpa [companionTail] using h

theorem mem_colon_element {I : Ideal R} {x a : R} :
    a ∈ I.colon ({x} : Set R) ↔ x * a ∈ I := by
  simp [smul_eq_mul, mul_comm]

theorem colon_adjoin_mul (J : Ideal R) (x v : R)
    (injectiveModulo : ∀ a : R, x * a ∈ J → a ∈ J) :
    (J ⊔ Ideal.span {x * v}).colon ({x} : Set R) = J ⊔ Ideal.span {v} := by
  ext a
  rw [mem_colon_element]
  constructor
  · intro ha
    obtain ⟨j, hj, w, hw, hsum⟩ := Submodule.mem_sup.mp ha
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hw
    have hcancel : x * (a - b * v) = j := by
      calc
        x * (a - b * v) = x * a - (x * v) * b := by ring
        _ = j := by rw [← hsum, ← hb]; ring
    have hdiff : a - b * v ∈ J := injectiveModulo _ (by simpa only [hcancel] using hj)
    apply Submodule.mem_sup.mpr
    refine ⟨a - b * v, hdiff, b * v, ?_, by ring⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · intro ha
    obtain ⟨j, hj, w, hw, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    apply Submodule.mem_sup.mpr
    refine ⟨x * j, Ideal.mul_mem_left _ _ hj, b * (x * v), ?_, by ring⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

theorem companion_colon {ι : Type*} (previous multiplier : ι → R) (last x : R)
    (injectiveModulo :
      ∀ a : R, x * a ∈ coefficientIdeal (companionTail previous multiplier last) →
        a ∈ coefficientIdeal (companionTail previous multiplier last)) :
    (coefficientIdeal (companionTail previous multiplier last) ⊔ Ideal.span {x * last}).colon
        ({x} : Set R) =
      coefficientIdeal previous ⊔ Ideal.span {last} := by
  rw [colon_adjoin_mul _ _ _ injectiveModulo, companion_tail_adjoin]

theorem colon_pow_succ (I : Ideal R) (x : R) (q : ℕ) :
    I.colon ({x ^ (q + 1)} : Set R) =
      (I.colon ({x} : Set R)).colon ({x ^ q} : Set R) := by
  ext a
  simp only [mem_colon_element, pow_succ, mul_assoc, mul_comm (x ^ q) x]

theorem colon_pow_zero (I : Ideal R) (x : R) : I.colon ({x ^ 0} : Set R) = I := by
  ext a
  rw [mem_colon_element, pow_zero, one_mul]

theorem colon_pow_of_chain (I : ℕ → Ideal R) (x : R)
    (step : ∀ b, (I (b + 1)).colon ({x} : Set R) = I b)
    (base : x ∈ I 0) (b q : ℕ) :
    (I b).colon ({x ^ q} : Set R) = if q ≤ b then I (b - q) else ⊤ := by
  induction q generalizing b with
  | zero => rw [colon_pow_zero]; simp
  | succ q ih =>
      cases b with
      | zero =>
          have hq : ¬ q.succ ≤ 0 := by omega
          simp only [hq, ↓reduceIte]
          ext a
          rw [mem_colon_element]
          refine iff_of_true ?_ (by simp)
          rw [pow_succ, mul_assoc, mul_comm x a, ← mul_assoc]
          exact Ideal.mul_mem_left _ _ base
      | succ b =>
          rw [colon_pow_succ, step, ih]
          simp

noncomputable def remainderCoefficient (h : R[X]) (B j : ℕ) : R :=
  ((X ^ B) %ₘ h).coeff j

noncomputable def remainderIdeal (h : R[X]) (m B : ℕ) : Ideal R :=
  coefficientIdeal (fun i : Fin m => remainderCoefficient h B i)

theorem remainder_step_poly [Nontrivial R] (h : R[X]) (hm : h.Monic)
    {n : ℕ} (hn : h.natDegree = n + 1) (B : ℕ) :
    (X ^ (B + 1)) %ₘ h =
      X * ((X ^ B) %ₘ h) - C (remainderCoefficient h B n) * h := by
  let r : R[X] := (X ^ B) %ₘ h
  have hdeg : h.degree = (n + 1 : ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero, hn]
  have hr : r.degree < (n + 1 : ℕ) := hdeg ▸ degree_modByMonic_lt _ hm
  have hsmall : (X * r - C (r.coeff n) * h).degree < h.degree := by
    rw [hdeg, degree_lt_iff_coeff_zero]
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    simp only [coeff_sub, coeff_X_mul, coeff_C_mul]
    by_cases hje : j = n
    · subst j
      have hlead : h.coeff n.succ = 1 := by simpa only [hn] using hm.coeff_natDegree
      rw [hlead, mul_one, sub_self]
    · have hnj : n + 1 ≤ j := by omega
      have hhr : r.coeff j = 0 := (degree_lt_iff_coeff_zero r (n + 1)).mp hr j hnj
      have hhh : h.coeff (j + 1) = 0 := by
        apply coeff_eq_zero_of_degree_lt
        rw [hdeg]
        exact_mod_cast (show n + 1 < j + 1 by omega)
      simp [hhr, hhh]
  have hdvd : h ∣ X ^ (B + 1) - (X * r - C (r.coeff n) * h) := by
    have hdiv := modByMonic_add_div (X ^ B : R[X]) h
    change r + h * ((X ^ B) /ₘ h) = _ at hdiv
    use X * ((X ^ B) /ₘ h) + C (r.coeff n)
    calc
      _ = X * (X ^ B) - (X * r - C (r.coeff n) * h) := by rw [pow_succ, mul_comm (X ^ B) X]
      _ = _ := by
        conv_lhs => rw [← hdiv]
        simp only [mul_add]
        ring
  rw [modByMonic_eq_of_dvd_sub hm hdvd, (modByMonic_eq_self_iff hm).mpr hsmall]
  rfl

theorem remainder_step_constant [Nontrivial R] (h : R[X]) (hm : h.Monic)
    {n : ℕ} (hn : h.natDegree = n + 1) (B : ℕ) :
    remainderCoefficient h (B + 1) 0 = - h.coeff 0 * remainderCoefficient h B n := by
  unfold remainderCoefficient at *
  rw [remainder_step_poly h hm hn B, coeff_sub, coeff_X_mul_zero, coeff_C_mul]
  unfold remainderCoefficient
  ring

theorem remainder_step_succ [Nontrivial R] (h : R[X]) (hm : h.Monic)
    {n : ℕ} (hn : h.natDegree = n + 1) (B j : ℕ) :
    remainderCoefficient h (B + 1) (j + 1) =
      remainderCoefficient h B j - h.coeff (j + 1) * remainderCoefficient h B n := by
  unfold remainderCoefficient at *
  rw [remainder_step_poly h hm hn B, coeff_sub, coeff_X_mul, coeff_C_mul]
  unfold remainderCoefficient
  ring

theorem remainder_one_variable (a : R) (B : ℕ) :
    remainderCoefficient (X - C a) B 0 = a ^ B := by
  rw [remainderCoefficient, modByMonic_X_sub_C_eq_C_eval, eval_pow, eval_X,
    coeff_C_zero]

theorem monic_dvd_X_pow [IsDomain R] {h : R[X]} (hm : h.Monic)
    {B : ℕ} (hd : h ∣ X ^ B) : h = X ^ h.natDegree := by
  obtain ⟨k, _, hk⟩ := (dvd_prime_pow (prime_X : Prime (X : R[X])) B).mp hd
  have heq : h = X ^ k := by
    apply eq_of_monic_of_associated hm (monic_X_pow k)
    exact hk
  nth_rw 2 [heq]
  rw [natDegree_X_pow]
  exact heq

theorem low_coeff_mem_radical {h : R[X]} (hm : h.Monic) (B j : ℕ)
    (hj : j < h.natDegree) :
    h.coeff j ∈ (remainderIdeal h h.natDegree B).radical := by
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  intro J hJ
  obtain ⟨hcontain, hprime⟩ := hJ
  let _ : J.IsPrime := hprime
  let f : R →+* R ⧸ J := Ideal.Quotient.mk J
  let _ : Nontrivial R := f.domain_nontrivial
  have hmap : (h.map f).Monic := hm.map f
  have hn : (h.map f).natDegree = h.natDegree := hm.natDegree_map f
  have hzero : (X ^ B : (R ⧸ J)[X]) %ₘ (h.map f) = 0 := by
    have hrem : (X ^ B : (R ⧸ J)[X]) %ₘ (h.map f) = ((X ^ B) %ₘ h).map f := by
      rw [map_modByMonic f hm]
      simp
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rw [hrem, coeff_map, coeff_zero]
    by_cases hi : i < h.natDegree
    · apply (Ideal.Quotient.eq_zero_iff_mem).mpr
      exact hcontain (coefficient_mem (fun z : Fin h.natDegree => remainderCoefficient h B z)
        ⟨i, hi⟩)
    · have hsmall := degree_modByMonic_lt (X ^ B) hm
      have hcoeff : ((X ^ B) %ₘ h).coeff i = 0 := by
        apply coeff_eq_zero_of_degree_lt
        apply hsmall.trans_le
        exact degree_le_natDegree.trans (by exact_mod_cast (Nat.le_of_not_gt hi))
      simp [hcoeff]
  have hdvd := (modByMonic_eq_zero_iff_dvd hmap).mp hzero
  have heq : h.map f = X ^ h.natDegree := (monic_dvd_X_pow hmap hdvd).trans (by rw [hn])
  have hcoeff := congrArg (fun p : (R ⧸ J)[X] => p.coeff j) heq
  rw [coeff_map, coeff_X_pow] at hcoeff
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  simpa [Nat.ne_of_lt hj] using hcoeff

section Universal

variable (K : Type*) [CommRing K]

/- The variable indexed by j encodes the negative of the coefficient at X^j.
   In elementary symmetric coordinates it is (-1)^(m-j+1) * e_(m-j). -/
noncomputable def universalDivisor (m : ℕ) : Polynomial (MvPolynomial (Fin m) K) :=
  X ^ m - ∑ j : Fin m, C (MvPolynomial.X j) * X ^ (j : ℕ)

def coefficientWeight (m : ℕ) (j : Fin m) : ℕ := m - (j : ℕ)

theorem universalDivisor_coeff_low {m : ℕ} (j : Fin m) :
    (universalDivisor K m).coeff j = - MvPolynomial.X j := by
  classical
  simp only [universalDivisor, coeff_sub, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
  simp only [Nat.ne_of_lt j.isLt, ↓reduceIte]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hji : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
    simp [hji]
  · simp

theorem universalDivisor_coeff_high {m j : ℕ} (hj : m ≤ j) :
    (universalDivisor K m).coeff j = if j = m then 1 else 0 := by
  classical
  simp only [universalDivisor, coeff_sub, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
  have hsum : (∑ i : Fin m, (if j = i.val then MvPolynomial.X (R := K) i else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hij : j ≠ i.val := by have hi := i.isLt; omega
    simp [hij]
  rw [hsum, sub_zero]

theorem universalDivisor_monic (m : ℕ) : (universalDivisor K m).Monic := by
  have htop : (universalDivisor K m).coeff m = 1 := by
    simp [universalDivisor_coeff_high K (le_refl m)]
  apply monic_of_degree_le m _ htop
  apply (degree_le_iff_coeff_zero _ _).mpr
  intro j hj
  have hmj : m < j := by exact_mod_cast hj
  simp [universalDivisor_coeff_high K hmj.le, Nat.ne_of_gt hmj]

variable [Nontrivial K]

theorem universalDivisor_natDegree (m : ℕ) :
    (universalDivisor K m).natDegree = m := by
  have htop : (universalDivisor K m).coeff m ≠ 0 := by
    simp [universalDivisor_coeff_high K (le_refl m)]
  apply le_antisymm _ (le_natDegree_of_ne_zero htop)
  apply natDegree_le_of_degree_le
  apply (degree_le_iff_coeff_zero _ _).mpr
  intro j hj
  have hmj : m < j := by exact_mod_cast hj
  simp [universalDivisor_coeff_high K hmj.le, Nat.ne_of_gt hmj]

theorem universal_variable_mem_radical {m : ℕ} (B : ℕ) (j : Fin m) :
    MvPolynomial.X j ∈ (remainderIdeal (universalDivisor K m) m B).radical := by
  have hdeg := universalDivisor_natDegree K m
  have hm := universalDivisor_monic K m
  have hj : (j : ℕ) < (universalDivisor K m).natDegree := by rw [hdeg]; exact j.isLt
  have h := low_coeff_mem_radical hm B j hj
  rw [hdeg, universalDivisor_coeff_low K j] at h
  have hn := (remainderIdeal (universalDivisor K m) m B).radical.neg_mem h
  simpa only [neg_neg] using hn

theorem universal_remainder_small {m B : ℕ} (hB : B < m) (j : Fin m) :
    remainderCoefficient (universalDivisor K m) B j = if j.val = B then 1 else 0 := by
  have hsmall : (X ^ B : Polynomial (MvPolynomial (Fin m) K)).degree <
      (universalDivisor K m).degree := by
    rw [degree_X_pow, degree_eq_natDegree (universalDivisor_monic K m).ne_zero,
      universalDivisor_natDegree K m]
    exact_mod_cast hB
  unfold remainderCoefficient
  rw [(modByMonic_eq_self_iff (universalDivisor_monic K m)).mpr hsmall, coeff_X_pow]

theorem universal_remainder_homogeneous {m : ℕ} (B : ℕ) (j : Fin m) :
    (remainderCoefficient (universalDivisor K m) B j).IsWeightedHomogeneous
      (coefficientWeight m) (B - j.val) := by
  induction B generalizing j with
  | zero =>
      rw [universal_remainder_small K (Nat.zero_lt_of_lt j.isLt) j]
      by_cases hj : j.val = 0
      · simpa [hj] using
          (MvPolynomial.isWeightedHomogeneous_one K (coefficientWeight m))
      · simpa [hj] using
          (MvPolynomial.isWeightedHomogeneous_zero K (coefficientWeight m) 0)
  | succ B ih =>
      by_cases hB : B + 1 < m
      · rw [universal_remainder_small K hB j]
        by_cases hj : j.val = B + 1
        · simpa [hj] using
            (MvPolynomial.isWeightedHomogeneous_one K (coefficientWeight m))
        · simpa [hj] using (MvPolynomial.isWeightedHomogeneous_zero K
            (coefficientWeight m) (B + 1 - j.val))
      · have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
        let h := universalDivisor K (n + 1)
        let last : Fin (n + 1) := ⟨n, by omega⟩
        have hnB : n ≤ B := by omega
        have hmon := universalDivisor_monic K (n + 1)
        have hdeg := universalDivisor_natDegree K (n + 1)
        have ht := ih last
        have hx := MvPolynomial.isWeightedHomogeneous_X (R := K)
          (coefficientWeight (n + 1)) j
        have hjlt := j.isLt
        have hw : coefficientWeight (n + 1) j + (B - last.val) = B + 1 - j.val := by
          simp only [coefficientWeight, last]
          omega
        have hprod := hx.mul ht
        rw [hw] at hprod
        obtain ⟨j, hj⟩ := j
        cases j with
        | zero =>
            rw [remainder_step_constant h hmon hdeg B]
            change MvPolynomial.IsWeightedHomogeneous _
              (- (h.coeff (⟨0, hj⟩ : Fin (n + 1))) * remainderCoefficient h B n) _
            rw [universalDivisor_coeff_low K, neg_neg]
            exact hprod
        | succ j =>
            rw [remainder_step_succ h hmon hdeg B j]
            change MvPolynomial.IsWeightedHomogeneous _
              (remainderCoefficient h B j -
              h.coeff (⟨j + 1, hj⟩ : Fin (n + 1)) * remainderCoefficient h B n) _
            rw [universalDivisor_coeff_low K, neg_mul, sub_neg_eq_add]
            have hprev := ih ⟨j, by omega⟩
            have hd : B + 1 - (⟨j.succ, hj⟩ : Fin (n + 1)).val = B - j := by simp
            rw [← hd] at hprev
            exact hprev.add hprod

theorem universal_remainder_base (n : ℕ) (j : Fin (n + 1)) :
    remainderCoefficient (universalDivisor K (n + 1)) (n + 1) j = MvPolynomial.X j := by
  let h := universalDivisor K (n + 1)
  have hm := universalDivisor_monic K (n + 1)
  have hn := universalDivisor_natDegree K (n + 1)
  have hlast : remainderCoefficient h n (Fin.last n : Fin (n + 1)) = 1 := by
    rw [universal_remainder_small K (Nat.lt_succ_self n) (Fin.last n)]
    simp
  refine Fin.cases (motive := fun j =>
    remainderCoefficient h (n + 1) j = MvPolynomial.X j) ?_ ?_ j
  · change remainderCoefficient h (n + 1) 0 = MvPolynomial.X 0
    rw [remainder_step_constant h hm hn n]
    change -(h.coeff ((0 : Fin (n + 1)) : ℕ)) *
      remainderCoefficient h n (Fin.last n : Fin (n + 1)) = _
    rw [universalDivisor_coeff_low K, hlast, neg_neg, mul_one]
  · intro j
    change remainderCoefficient h (n + 1) (j.val + 1) = MvPolynomial.X j.succ
    rw [remainder_step_succ h hm hn n j.val]
    have hprev : remainderCoefficient h n j.castSucc = 0 := by
      rw [universal_remainder_small K (Nat.lt_succ_self n) j.castSucc]
      simp [Nat.ne_of_lt j.isLt]
    change remainderCoefficient h n j.castSucc -
      h.coeff (j.succ : ℕ) * remainderCoefficient h n (Fin.last n : Fin (n + 1)) = _
    rw [hprev, hlast, universalDivisor_coeff_low K, mul_one, sub_neg_eq_add, zero_add]

theorem universal_step_zero (n B : ℕ) :
    remainderCoefficient (universalDivisor K (n + 1)) (B + 1) 0 =
      MvPolynomial.X 0 *
        remainderCoefficient (universalDivisor K (n + 1)) B (Fin.last n) := by
  let h := universalDivisor K (n + 1)
  rw [remainder_step_constant h (universalDivisor_monic K _)
    (universalDivisor_natDegree K _) B]
  change - h.coeff ((0 : Fin (n + 1)) : ℕ) * _ = _
  rw [universalDivisor_coeff_low K, neg_neg]
  rfl

theorem universal_step_succ (n B : ℕ) (i : Fin n) :
    remainderCoefficient (universalDivisor K (n + 1)) (B + 1) i.succ =
      remainderCoefficient (universalDivisor K (n + 1)) B i.castSucc +
        MvPolynomial.X i.succ *
          remainderCoefficient (universalDivisor K (n + 1)) B (Fin.last n) := by
  let h := universalDivisor K (n + 1)
  change remainderCoefficient h (B + 1) (i.val + 1) = _
  rw [remainder_step_succ h (universalDivisor_monic K _)
    (universalDivisor_natDegree K _) B i.val]
  change remainderCoefficient h B i.castSucc - h.coeff (i.succ : ℕ) * _ = _
  rw [universalDivisor_coeff_low K, neg_mul, sub_neg_eq_add]
  rfl

theorem specialized_vanish_below {S : Type*} [CommRing S] {n B : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K →+* S) (cutoff : ℕ)
    (hzero : ∀ i : Fin (n + 1), i.val < cutoff → f (MvPolynomial.X i) = 0)
    (hB : n + 1 ≤ B) (i : Fin (n + 1)) (hi : i.val < cutoff) :
    f (remainderCoefficient (universalDivisor K (n + 1)) B i) = 0 := by
  induction B, hB using Nat.le_induction generalizing i with
  | base => simpa only [universal_remainder_base K] using hzero i hi
  | succ B hB ih =>
      refine Fin.cases (motive := fun i => i.val < cutoff →
        f (remainderCoefficient (universalDivisor K (n + 1)) (B + 1) i) = 0)
        ?_ ?_ i hi
      · intro h
        change f (remainderCoefficient (universalDivisor K (n + 1)) (B + 1) 0) = 0
        rw [universal_step_zero K n B, map_mul, hzero 0 h, zero_mul]
      · intro j h
        have hj : j.castSucc.val < cutoff := by simpa using Nat.lt_of_succ_lt h
        rw [universal_step_succ K n B j, map_add, map_mul, ih j.castSucc hj,
          hzero j.succ h, zero_mul, add_zero]

theorem specialized_last_one {S : Type*} [CommRing S] {n B : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K →+* S)
    (hlast : f (MvPolynomial.X (Fin.last n)) = 1)
    (hlow : ∀ i : Fin (n + 1), i.val < n → f (MvPolynomial.X i) = 0)
    (hB : n + 1 ≤ B) :
    f (remainderCoefficient (universalDivisor K (n + 1)) B (Fin.last n)) = 1 := by
  induction B, hB using Nat.le_induction with
  | base => simpa only [universal_remainder_base K] using hlast
  | succ B hB ih =>
      cases n with
      | zero =>
          change f (remainderCoefficient (universalDivisor K (0 + 1)) (B + 1) 0) = 1
          rw [universal_step_zero K 0 B, map_mul, show f (MvPolynomial.X 0) = 1 from hlast,
            ih, mul_one]
      | succ n =>
          let i : Fin (n + 1) := Fin.last n
          have he : i.succ = Fin.last (n + 1) := by apply Fin.ext; rfl
          rw [← he, universal_step_succ K (n + 1) B i, map_add, map_mul, he, hlast, ih]
          have hi : i.castSucc.val < n + 1 := Nat.lt_succ_self n
          rw [specialized_vanish_below K f (n + 1) hlow hB i.castSucc hi, zero_add, mul_one]

theorem universal_remainder_nonzero {n B : ℕ} (hB : n + 1 ≤ B) (i : Fin (n + 1)) :
    remainderCoefficient (universalDivisor K (n + 1)) B i ≠ 0 := by
  classical
  let last : Fin (n + 1) := Fin.last n
  let values (j : Fin (n + 1)) : K[X] :=
    if j = last then 1 else if j = i then X else 0
  let f : MvPolynomial (Fin (n + 1)) K →+* K[X] := MvPolynomial.eval₂Hom C values
  let g : MvPolynomial (Fin (n + 1)) K →+* K := (evalRingHom 0).comp f
  have hl : g (MvPolynomial.X last) = 1 := by simp [g, f, values]
  have hlow : ∀ j : Fin (n + 1), j.val < n → g (MvPolynomial.X j) = 0 := by
    intro j hj
    have hne : j ≠ last := fun he => (Nat.ne_of_lt hj) (congrArg Fin.val he)
    by_cases hj' : j = i
    · subst j
      simp [g, f, values, hne]
    · simp [g, f, values, hne, hj']
  by_cases hie : i = last
  · intro hnz
    have h := specialized_last_one K g hl hlow hB
    rw [hie] at hnz
    rw [hnz, map_zero] at h
    exact zero_ne_one h
  · have hbelow : ∀ j : Fin (n + 1), j.val < i.val → f (MvPolynomial.X j) = 0 := by
      intro j hj
      have hji : j ≠ i := fun e => (Nat.ne_of_lt hj) (congrArg Fin.val e)
      have hjlast : j ≠ last := fun e => by
        have hm : j.val = n := congrArg Fin.val e
        have hi := i.isLt
        omega
      simp [f, values, hjlast, hji]
    have hiX : f (MvPolynomial.X i) = X := by simp [f, values, hie]
    have key : (f (remainderCoefficient (universalDivisor K (n + 1)) B i)).coeff 1 = 1 := by
      cases B, hB using Nat.le_induction with
      | base => rw [universal_remainder_base K, hiX, coeff_X_one]
      | succ B hB =>
          have hlcoeff : (f (remainderCoefficient (universalDivisor K (n + 1)) B last)).coeff 0 =
              1 := by
            rw [coeff_zero_eq_eval_zero]
            exact specialized_last_one K g hl hlow hB
          have hmul :
              f (remainderCoefficient (universalDivisor K (n + 1)) (B + 1) i) =
                X * f (remainderCoefficient (universalDivisor K (n + 1)) B last) := by
            obtain ⟨j, hj⟩ := i
            cases j with
            | zero =>
                change f (remainderCoefficient (universalDivisor K (n + 1)) (B + 1) 0) = _
                rw [universal_step_zero K n B, map_mul]
                exact congrArg (fun p => p * f (remainderCoefficient
                  (universalDivisor K (n + 1)) B last)) hiX
            | succ j =>
                let prev : Fin n := ⟨j, by omega⟩
                change f (remainderCoefficient (universalDivisor K (n + 1)) (B + 1) prev.succ) = _
                rw [universal_step_succ K n B prev, map_add, map_mul]
                have hp := specialized_vanish_below K f j.succ hbelow hB prev.castSucc (by simp [prev])
                rw [hp, zero_add]
                exact congrArg (fun p => p * f (remainderCoefficient
                  (universalDivisor K (n + 1)) B last)) hiX
          rw [hmul, coeff_X_mul]
          exact hlcoeff
    intro hnz
    rw [hnz, map_zero, coeff_zero] at key
    exact zero_ne_one key

noncomputable def universalTail (n B : ℕ) : Ideal (MvPolynomial (Fin (n + 1)) K) :=
  coefficientIdeal (fun j : Fin n =>
    remainderCoefficient (universalDivisor K (n + 1)) B j.succ)

theorem universal_colon_step (n B : ℕ)
    (injectiveModulo : ∀ a : MvPolynomial (Fin (n + 1)) K,
      MvPolynomial.X 0 * a ∈ universalTail K n (B + 1) → a ∈ universalTail K n (B + 1)) :
    (remainderIdeal (universalDivisor K (n + 1)) (n + 1) (B + 1)).colon
        ({MvPolynomial.X 0} : Set (MvPolynomial (Fin (n + 1)) K)) =
      remainderIdeal (universalDivisor K (n + 1)) (n + 1) B := by
  let h := universalDivisor K (n + 1)
  let prev (j : Fin n) := remainderCoefficient h B j.castSucc
  let mult (j : Fin n) : MvPolynomial (Fin (n + 1)) K := MvPolynomial.X j.succ
  let last := remainderCoefficient h B (Fin.last n : Fin (n + 1))
  have hm := universalDivisor_monic K (n + 1)
  have hn := universalDivisor_natDegree K (n + 1)
  have hh : universalTail K n (B + 1) = coefficientIdeal (companionTail prev mult last) := by
    unfold universalTail
    congr 1
    funext j
    change remainderCoefficient h (B + 1) (j.val + 1) = prev j + mult j * last
    rw [remainder_step_succ h hm hn B j.val]
    change remainderCoefficient h B j.castSucc - h.coeff (j.succ : ℕ) * last =
      prev j + mult j * last
    rw [universalDivisor_coeff_low K, neg_mul, sub_neg_eq_add]
  have h0 : remainderCoefficient h (B + 1) 0 = MvPolynomial.X 0 * last := by
    rw [remainder_step_constant h hm hn B]
    change - h.coeff ((0 : Fin (n + 1)) : ℕ) * last = _
    rw [universalDivisor_coeff_low K, neg_neg]
  have hprev : remainderIdeal h (n + 1) B = coefficientIdeal prev ⊔ Ideal.span {last} := by
    exact coefficientIdeal_fin_last _
  have hnew : remainderIdeal h (n + 1) (B + 1) =
      coefficientIdeal (companionTail prev mult last) ⊔ Ideal.span {MvPolynomial.X 0 * last} := by
    rw [← hh]
    refine (coefficientIdeal_fin_zero _).trans ?_
    change universalTail K n (B + 1) ⊔ Ideal.span {remainderCoefficient h (B + 1) 0} =
      universalTail K n (B + 1) ⊔ Ideal.span {MvPolynomial.X 0 * last}
    rw [h0]
  rw [hnew, hprev]
  apply companion_colon
  simpa only [hh] using injectiveModulo

theorem universal_colon_powers (n b q : ℕ)
    (injectiveModulo : ∀ B, n + 1 ≤ B → ∀ a : MvPolynomial (Fin (n + 1)) K,
      MvPolynomial.X 0 * a ∈ universalTail K n (B + 1) → a ∈ universalTail K n (B + 1)) :
    let I (r : ℕ) := remainderIdeal (universalDivisor K (n + 1)) (n + 1) (n + 1 + r)
    (I b).colon ({(MvPolynomial.X 0) ^ q} : Set (MvPolynomial (Fin (n + 1)) K)) =
      if q ≤ b then I (b - q) else ⊤ := by
  dsimp only
  refine colon_pow_of_chain
    (fun r => remainderIdeal (universalDivisor K (n + 1)) (n + 1) (n + 1 + r))
    (MvPolynomial.X 0) ?_ ?_ b q
  · intro B
    exact universal_colon_step K n (n + 1 + B) (injectiveModulo _ (by omega))
  · rw [← universal_remainder_base K n 0]
    exact coefficient_mem (fun j : Fin (n + 1) =>
      remainderCoefficient (universalDivisor K (n + 1)) (n + 1) j) 0

end Universal

theorem universal_colon_one_variable {F : Type*} [Field F] (b q : ℕ) :
    let I (r : ℕ) := remainderIdeal (universalDivisor F 1) 1 (1 + r)
    (I b).colon ({(MvPolynomial.X 0) ^ q} : Set (MvPolynomial (Fin 1) F)) =
      if q ≤ b then I (b - q) else ⊤ := by
  apply universal_colon_powers F 0 b q
  intro B _ a ha
  have hbot : universalTail F 0 (B + 1) = ⊥ := by
    simp [universalTail, coefficientIdeal]
  rw [hbot] at ha ⊢
  rw [Submodule.mem_bot] at ha ⊢
  exact (mul_eq_zero.mp ha).resolve_left (MvPolynomial.X_ne_zero _)

theorem universal_quotient_finite {F : Type*} [Field F] (m B : ℕ) :
    Module.Finite F (MvPolynomial (Fin m) F ⧸ remainderIdeal (universalDivisor F m) m B) := by
  let I := remainderIdeal (universalDivisor F m) m B
  let A := MvPolynomial (Fin m) F ⧸ I
  let q : MvPolynomial (Fin m) F →ₐ[F] A := Ideal.Quotient.mkₐ F I
  have hvar (i : Fin m) : IsIntegral F (q (MvPolynomial.X i)) := by
    obtain ⟨e, he⟩ := Ideal.mem_radical_iff.mp (universal_variable_mem_radical F B i)
    refine ⟨X ^ e, monic_X_pow e, ?_⟩
    change (aeval (q (MvPolynomial.X i))) (X ^ e : F[X]) = 0
    rw [aeval_X_pow, ← map_pow q]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr he
  let _ : Algebra.IsIntegral F A := by
    constructor
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective F I a
    induction p using MvPolynomial.induction_on with
    | C c => exact isIntegral_algebraMap
    | add p r hp hr => simpa only [map_add] using hp.add hr
    | mul_X p i hp => simpa only [map_mul] using hp.mul (hvar i)
  let _ : Algebra.FiniteType F A :=
    Algebra.FiniteType.of_surjective q (Ideal.Quotient.mkₐ_surjective F I)
  exact Algebra.IsIntegral.finite

theorem universal_quotient_artinian {F : Type*} [Field F] (m B : ℕ) :
    IsArtinianRing (MvPolynomial (Fin m) F ⧸ remainderIdeal (universalDivisor F m) m B) := by
  let _ := universal_quotient_finite (F := F) m B
  exact IsArtinianRing.of_finite F _

end WeightedRemainder


namespace WeightedRegular

open Polynomial WeightedRemainder
open scoped Pointwise

section GradedPermutation

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
variable (grade : ℕ → Submodule K A) [GradedRing grade]

theorem positive_no_fixed_quotient (I : Ideal A) (hI : I.IsHomogeneous grade)
    {a : A} {w : ℕ} (ha : a ∈ grade w) (hw : 0 < w)
    (N : Submodule A (A ⧸ (I : Submodule A A))) (hN : N = a • N) : N = ⊥ := by
  have hzero (n : ℕ) (p : A)
      (hp : (Submodule.Quotient.mk p : A ⧸ (I : Submodule A A)) ∈ N) :
      (DirectSum.decompose grade p n : A) ∈ I := by
    induction n using Nat.strong_induction_on generalizing p with
    | ind n ih =>
        have hmem : (Submodule.Quotient.mk p : A ⧸ (I : Submodule A A)) ∈ a • N := hN ▸ hp
        obtain ⟨y, hy, hxy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ a N).mp hmem
        obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective (I : Submodule A A) y
        have he : (Submodule.Quotient.mk p : A ⧸ (I : Submodule A A)) =
            Submodule.Quotient.mk (a * q) := hxy.symm
        have hdiff : p - a * q ∈ I := (Submodule.Quotient.eq _).mp he
        have hdiffn := (hI.mem_iff grade).mp hdiff n
        have hpart : (DirectSum.decompose grade (a * q) n : A) ∈ I := by
          rw [DirectSum.coe_decompose_mul_of_left_mem grade n ha]
          by_cases h : w ≤ n
          · simp only [h, ↓reduceIte]
            exact I.mul_mem_left a (ih (n - w) (by omega) q hy)
          · simp [h]
        have hd : (DirectSum.decompose grade (p - a * q) n : A) =
            (DirectSum.decompose grade p n : A) - (DirectSum.decompose grade (a * q) n : A) := by
          rw [DirectSum.decompose_sub]
          simp
        rw [hd] at hdiffn
        have hsum := I.add_mem hdiffn hpart
        rw [sub_add_cancel] at hsum
        exact hsum
  apply le_antisymm _ bot_le
  intro y hy
  obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective (I : Submodule A A) y
  have hpmem := (hI.mem_iff grade).mpr fun n => hzero n p hy
  have hz : (Submodule.mkQ (I : Submodule A A)) p = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hpmem
  simpa only [Submodule.mem_bot] using hz

theorem grade_regular_permute (L L' : List A) (hp : L.Perm L')
    (hL : RingTheory.Sequence.IsWeaklyRegular A L)
    (hpos : ∀ a ∈ L, ∃ d : ℕ, 0 < d ∧ a ∈ grade d) :
    RingTheory.Sequence.IsWeaklyRegular A L' := by
  apply hL.prototype_perm hp
  intro a b ps hsub
  have ha : a ∈ L := hsub.subset (by simp)
  obtain ⟨w, hw, haw⟩ := hpos a ha
  have hI : (Ideal.ofList ps).IsHomogeneous grade := by
    apply Ideal.homogeneous_span
    intro r hr
    have hr' : r ∈ ps := hr
    obtain ⟨d, _, hd⟩ := hpos r (hsub.subset (by simp [hr']))
    exact ⟨d, hd⟩
  have he : (Ideal.ofList ps • (⊤ : Submodule A A)) = (Ideal.ofList ps : Submodule A A) := by
    rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
    rfl
  rw [he]
  exact positive_no_fixed_quotient grade _ hI haw hw _

end GradedPermutation

section Specialization

variable (K : Type*) [CommRing K]

noncomputable def dropFirst (m : ℕ) : MvPolynomial (Fin (m + 1)) K →+* MvPolynomial (Fin m) K :=
  (Polynomial.evalRingHom 0).comp (MvPolynomial.finSuccEquiv K m).toRingEquiv.toRingHom

@[simp] theorem dropFirst_C (m : ℕ) (a : K) :
    dropFirst K m (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [dropFirst, MvPolynomial.finSuccEquiv_apply]

@[simp] theorem dropFirst_zero (m : ℕ) : dropFirst K m (MvPolynomial.X 0) = 0 := by
  simp [dropFirst, MvPolynomial.finSuccEquiv_X_zero]

@[simp] theorem dropFirst_succ (m : ℕ) (i : Fin m) :
    dropFirst K m (MvPolynomial.X i.succ) = MvPolynomial.X i := by
  simp [dropFirst, MvPolynomial.finSuccEquiv_X_succ]

theorem dropFirst_surjective (m : ℕ) : Function.Surjective (dropFirst K m) := by
  intro p
  use (MvPolynomial.finSuccEquiv K m).symm (C p)
  simp [dropFirst]

theorem dropFirst_ker (m : ℕ) :
    RingHom.ker (dropFirst K m) = Ideal.span {MvPolynomial.X 0} := by
  ext p
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change ((MvPolynomial.finSuccEquiv K m) p).eval 0 = 0 ↔ MvPolynomial.X 0 ∣ p
  rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.X_dvd_iff,
    ← MvPolynomial.finSuccEquiv_X_zero (n := m) (R := K)]
  constructor
  · intro hd
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd (MvPolynomial.finSuccEquiv K m).symm hd
  · exact map_dvd (MvPolynomial.finSuccEquiv K m)

theorem dropFirst_divisor (m : ℕ) :
    (universalDivisor K (m + 1)).map (dropFirst K m) = X * universalDivisor K m := by
  simp only [universalDivisor, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
  rw [Fin.sum_univ_succ]
  simp only [dropFirst_zero, map_zero, zero_mul, zero_add, dropFirst_succ]
  rw [pow_succ', mul_sub, Finset.mul_sum]
  apply congrArg (fun p : (MvPolynomial (Fin m) K)[X] => X * X ^ m - p)
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.val_succ, pow_succ']
  ring

theorem remainder_X_times [Nontrivial K] (h : K[X]) (hm : h.Monic) (B : ℕ) :
    (X ^ (B + 1)) %ₘ (X * h) = X * ((X ^ B) %ₘ h) := by
  apply (div_modByMonic_unique ((X ^ B) /ₘ h) (X * ((X ^ B) %ₘ h)) (monic_X.mul hm) ?_).2
  constructor
  · rw [mul_assoc, ← mul_add, modByMonic_add_div, pow_succ']
  · have hsmall := degree_modByMonic_lt (X ^ B) hm
    simp only [monic_X.degree_mul_comm, degree_mul_X]
    exact WithBot.add_lt_add_right (by simp) hsmall

theorem dropFirst_remainder_succ [Nontrivial K] (m B : ℕ) (i : Fin m) :
    dropFirst K m (remainderCoefficient (universalDivisor K (m + 1)) (B + 1) i.succ) =
      remainderCoefficient (universalDivisor K m) B i := by
  unfold remainderCoefficient
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic _ (universalDivisor_monic K _),
    Polynomial.map_pow, Polynomial.map_X, dropFirst_divisor,
    remainder_X_times _ _ (universalDivisor_monic K _) B]
  exact coeff_X_mul _ _

end Specialization

section RegularList

open RingTheory.Sequence

variable {R S : Type*} [CommRing R] [CommRing S]

def RegularAt (J : Ideal R) (a : R) : Prop := ∀ x : R, a * x ∈ J → x ∈ J

theorem ideal_smul_top (I : Ideal R) : I • (⊤ : Submodule R R) = (I : Submodule R R) := by
  rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
  rfl

theorem regularAt_iff (J : Ideal R) (a : R) :
    IsSMulRegular (R ⧸ (J : Submodule R R)) a ↔ RegularAt J a := by
  rw [isSMulRegular_on_quot_iff_lsmul_comap_le]
  rfl

theorem weakList_iff (L : List R) :
    IsWeaklyRegular R L ↔ ∀ i : Fin L.length, RegularAt (Ideal.ofList (L.take i)) L[i] := by
  rw [isWeaklyRegular_iff_Fin]
  apply forall_congr'
  intro i
  rw [ideal_smul_top, regularAt_iff]

theorem weakList_cons_of_drop (a : R) (L : List R) (f : R →+* S)
    (hf : Function.Surjective f) (hker : RingHom.ker f = Ideal.span {a})
    (ha : RegularAt ⊥ a) (hL : IsWeaklyRegular S (L.map f)) :
    IsWeaklyRegular R (a :: L) := by
  rw [weakList_iff] at hL ⊢
  intro i
  refine Fin.cases (motive := fun i : Fin (L.length + 1) =>
    RegularAt (Ideal.ofList ((a :: L).take i)) (a :: L)[i]) ?_ ?_ i
  · simpa using ha
  · intro j
    let k : Fin (L.map f).length := ⟨j, by simp⟩
    have hcomp : (Ideal.ofList ((L.map f).take k)).comap f =
        Ideal.ofList (a :: L.take j) := by
      rw [← List.map_take, ← Ideal.map_ofList, Ideal.comap_map_of_surjective f hf,
        ← RingHom.ker_eq_comap_bot, hker, Ideal.ofList_cons, sup_comm]
    intro x hx
    change (a :: L)[j.succ.val] * x ∈ Ideal.ofList ((a :: L).take j.succ.val) at hx
    have hprod : L[j.val] * x ∈ Ideal.ofList (a :: L.take j) := by simpa using hx
    have hmap : f (L[j.val] * x) ∈ Ideal.ofList ((L.map f).take k) := by
      change L[j.val] * x ∈ (Ideal.ofList ((L.map f).take k)).comap f
      rwa [hcomp]
    have hgot := hL k (f x) (by simpa [k] using hmap)
    change x ∈ (Ideal.ofList ((L.map f).take k)).comap f at hgot
    simpa [hcomp] using hgot

theorem weakList_replace_after_first (a : R) (L M : List R)
    (h : L.map (Ideal.Quotient.mk (Ideal.span {a})) = M.map (Ideal.Quotient.mk (Ideal.span {a}))) :
    IsWeaklyRegular R (a :: L) ↔ IsWeaklyRegular R (a :: M) := by
  rw [isWeaklyRegular_cons_iff', isWeaklyRegular_cons_iff', h]

theorem weakList_snoc (L : List R) (a : R) :
    IsWeaklyRegular R (L ++ [a]) ↔ IsWeaklyRegular R L ∧ RegularAt (Ideal.ofList L) a := by
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff, ideal_smul_top, regularAt_iff]

noncomputable def descending {T : Type*} {m : ℕ} (a : Fin m → T) : List T := (List.ofFn a).reverse

theorem descending_cons_last {T : Type*} {m : ℕ} (a : Fin (m + 1) → T) :
    descending a = a (Fin.last m) :: descending (fun i : Fin m => a i.castSucc) := by
  rw [descending, List.ofFn_succ_last, List.reverse_append, List.reverse_singleton]
  rfl

theorem descending_snoc_zero {T : Type*} {m : ℕ} (a : Fin (m + 1) → T) :
    descending a = descending (fun i : Fin m => a i.succ) ++ [a 0] := by
  rw [descending, List.ofFn_succ, List.reverse_cons]
  rfl

theorem descending_map {T U : Type*} {m : ℕ} (a : Fin m → T) (f : T → U) :
    (descending a).map f = descending (f ∘ a) := by
  simp [descending, List.map_reverse, List.map_ofFn]

theorem descending_member {T : Type*} {m : ℕ} (a : Fin m → T) (x : T) :
    x ∈ descending a ↔ ∃ i, a i = x := by
  simp [descending, List.mem_ofFn]

end RegularList

section RemainderLists

open RingTheory.Sequence

variable (K : Type*) [Field K]

noncomputable def fullForms (m B : ℕ) : List (MvPolynomial (Fin m) K) :=
  descending (fun i : Fin m => remainderCoefficient (universalDivisor K m) B i)

noncomputable def tailForms (m B : ℕ) : List (MvPolynomial (Fin (m + 1)) K) :=
  descending (fun i : Fin m => remainderCoefficient (universalDivisor K (m + 1)) B i.succ)

theorem fullForms_snoc (m B : ℕ) :
    fullForms K (m + 1) B =
      tailForms K m B ++ [remainderCoefficient (universalDivisor K (m + 1)) B 0] := by
  exact descending_snoc_zero _

theorem fullForms_cons (m B : ℕ) :
    fullForms K (m + 1) B =
      remainderCoefficient (universalDivisor K (m + 1)) B (Fin.last m) ::
        descending (fun i : Fin m => remainderCoefficient (universalDivisor K (m + 1)) B i.castSucc) := by
  exact descending_cons_last _

theorem tailForms_drop (m B : ℕ) :
    (tailForms K m (B + 1)).map (dropFirst K m) = fullForms K m B := by
  unfold tailForms fullForms
  rw [descending_map]
  congr 1
  funext i
  exact dropFirst_remainder_succ K m B i

theorem tailForms_ideal (m B : ℕ) : Ideal.ofList (tailForms K m B) = universalTail K m B := by
  apply congrArg Ideal.span
  ext x
  exact descending_member _ _

theorem fullForms_ideal (m B : ℕ) :
    Ideal.ofList (fullForms K m B) = remainderIdeal (universalDivisor K m) m B := by
  apply congrArg Ideal.span
  ext x
  exact descending_member _ _

theorem tailForms_map_ideal (m B : ℕ) :
    (universalTail K m (B + 1)).map (dropFirst K m) =
      remainderIdeal (universalDivisor K m) m B := by
  rw [← tailForms_ideal, Ideal.map_ofList, tailForms_drop, fullForms_ideal]

noncomputable def tailQuotientEquiv (m B : ℕ) :
    (MvPolynomial (Fin (m + 1)) K ⧸
      (universalTail K m (B + 1) ⊔ Ideal.span {MvPolynomial.X 0})) ≃+*
      (MvPolynomial (Fin m) K ⧸ remainderIdeal (universalDivisor K m) m B) := by
  let f := (Ideal.Quotient.mk (remainderIdeal (universalDivisor K m) m B)).comp (dropFirst K m)
  have hf : Function.Surjective f :=
    Ideal.Quotient.mk_surjective.comp (dropFirst_surjective K m)
  have hk : RingHom.ker f = universalTail K m (B + 1) ⊔ Ideal.span {MvPolynomial.X 0} := by
    change (RingHom.ker (Ideal.Quotient.mk _)).comap (dropFirst K m) = _
    rw [Ideal.mk_ker, ← tailForms_map_ideal,
      Ideal.comap_map_of_surjective _ (dropFirst_surjective K m), ← RingHom.ker_eq_comap_bot,
      dropFirst_ker]
  exact (Ideal.quotEquivOfEq hk.symm).trans (f.quotientKerEquivOfSurjective hf)

theorem remainder_positive {m B : ℕ} (hB : m ≤ B) (j : Fin m) :
    ∃ d : ℕ, 0 < d ∧ remainderCoefficient (universalDivisor K m) B j ∈
      MvPolynomial.weightedHomogeneousSubmodule K (coefficientWeight m) d := by
  have hj := j.isLt
  exact ⟨B - j.val, by omega, universal_remainder_homogeneous K B j⟩

theorem weakList_tail_adjoin_first (m B : ℕ) (hB : m ≤ B)
    (hsmall : IsWeaklyRegular (MvPolynomial (Fin m) K) (fullForms K m B)) :
    IsWeaklyRegular (MvPolynomial (Fin (m + 1)) K) (tailForms K m (B + 1)) ∧
      RegularAt (universalTail K m (B + 1)) (MvPolynomial.X 0) := by
  let A := MvPolynomial (Fin (m + 1)) K
  let a : A := MvPolynomial.X 0
  let T := tailForms K m (B + 1)
  let grade := MvPolynomial.weightedHomogeneousSubmodule K (coefficientWeight (m + 1))
  let _ : GradedRing grade := MvPolynomial.weightedGradedAlgebra K (coefficientWeight (m + 1))
  have ha : RegularAt ⊥ a := by
    intro p hp
    rw [Submodule.mem_bot] at hp ⊢
    exact (mul_eq_zero.mp hp).resolve_left (MvPolynomial.X_ne_zero _)
  have hl : IsWeaklyRegular A (a :: T) := by
    apply weakList_cons_of_drop _ _ (dropFirst K m) (dropFirst_surjective K m) (dropFirst_ker K m) ha
    rwa [tailForms_drop K m B]
  have hpos : ∀ p ∈ a :: T, ∃ d : ℕ, 0 < d ∧ p ∈ grade d := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨m + 1, by omega,
        MvPolynomial.isWeightedHomogeneous_X (R := K) (coefficientWeight (m + 1)) 0⟩
    · obtain ⟨j, rfl⟩ := (descending_member _ _).mp hp
      exact remainder_positive K (by omega) j.succ
  have hperm : List.Perm (a :: T) (T ++ [a]) := by
    change List.Perm ([a] ++ T) (T ++ [a])
    exact List.perm_append_comm
  have hp := (weakList_snoc T a).mp (grade_regular_permute grade _ _ hperm hl hpos)
  rwa [tailForms_ideal] at hp

theorem preceding_last_regular_on_tail (m B : ℕ) (hB : m + 1 ≤ B)
    (hprec : IsWeaklyRegular (MvPolynomial (Fin (m + 1)) K) (fullForms K (m + 1) B)) :
    RegularAt (universalTail K m (B + 1))
      (remainderCoefficient (universalDivisor K (m + 1)) B (Fin.last m)) := by
  let A := MvPolynomial (Fin (m + 1)) K
  let v : A := remainderCoefficient (universalDivisor K (m + 1)) B (Fin.last m)
  let L := descending (fun i : Fin m => remainderCoefficient (universalDivisor K (m + 1)) B i.castSucc)
  let T := tailForms K m (B + 1)
  let grade := MvPolynomial.weightedHomogeneousSubmodule K (coefficientWeight (m + 1))
  let _ : GradedRing grade := MvPolynomial.weightedGradedAlgebra K (coefficientWeight (m + 1))
  let f := Ideal.Quotient.mk (Ideal.span {v})
  have hmap : L.map f = T.map f := by
    simp only [L, T, tailForms, descending_map]
    congr 1
    funext j
    change f (remainderCoefficient (universalDivisor K (m + 1)) B j.castSucc) =
      f (remainderCoefficient (universalDivisor K (m + 1)) (B + 1) j.succ)
    have hv : f v = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self v)
    rw [universal_step_succ K m B j, map_add, map_mul]
    change f _ = f _ + f (MvPolynomial.X j.succ) * f v
    rw [hv, mul_zero, add_zero]
  have hL : IsWeaklyRegular A (v :: L) := by
    simpa only [fullForms_cons K m B] using hprec
  have hT : IsWeaklyRegular A (v :: T) := (weakList_replace_after_first v L T hmap).mp hL
  have hpos : ∀ p ∈ v :: T, ∃ d : ℕ, 0 < d ∧ p ∈ grade d := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact remainder_positive K hB (Fin.last m)
    · obtain ⟨j, rfl⟩ := (descending_member _ _).mp hp
      exact remainder_positive K (by omega) j.succ
  have hperm : List.Perm (v :: T) (T ++ [v]) := by
    change List.Perm ([v] ++ T) (T ++ [v])
    exact List.perm_append_comm
  have hp := ((weakList_snoc T v).mp (grade_regular_permute grade _ _ hperm hT hpos)).2
  rwa [tailForms_ideal] at hp

theorem weakly_regular_fullForms (m B : ℕ) (hB : m ≤ B) :
    IsWeaklyRegular (MvPolynomial (Fin m) K) (fullForms K m B) := by
  induction m generalizing B with
  | zero => simp [fullForms, descending]
  | succ m ihm =>
      induction B, hB using Nat.le_induction with
      | base =>
          have htail := weakList_tail_adjoin_first K m m le_rfl (ihm m le_rfl)
          rw [fullForms_snoc K m (m + 1)]
          change IsWeaklyRegular _
            (tailForms K m (m + 1) ++ [remainderCoefficient (universalDivisor K (m + 1))
              (m + 1) ((0 : Fin (m + 1)) : ℕ)])
          rw [universal_remainder_base K m 0, weakList_snoc, tailForms_ideal]
          exact htail
      | succ B hB ihB =>
          have hmB : m ≤ B := by omega
          have htail := weakList_tail_adjoin_first K m B hmB (ihm B hmB)
          have hv := preceding_last_regular_on_tail K m B hB ihB
          rw [fullForms_snoc, universal_step_zero K m B, weakList_snoc, tailForms_ideal]
          refine ⟨htail.1, ?_⟩
          intro p hp
          apply hv p
          exact htail.2 _ (by simpa only [mul_assoc] using hp)

theorem universal_tail_injective (m B : ℕ) (hB : m ≤ B) :
    RegularAt (universalTail K m (B + 1)) (MvPolynomial.X 0) :=
  (weakList_tail_adjoin_first K m B hB (weakly_regular_fullForms K m B hB)).2

theorem regular_of_positive_forms {m : ℕ} (L : List (MvPolynomial (Fin m) K))
    (hweak : IsWeaklyRegular (MvPolynomial (Fin m) K) L)
    (hpos : ∀ a ∈ L, ∃ d : ℕ, 0 < d ∧ a.IsWeightedHomogeneous (coefficientWeight m) d) :
    IsRegular (MvPolynomial (Fin m) K) L := by
  refine ⟨hweak, ?_⟩
  rw [ideal_smul_top]
  intro heq
  have hcontain : Ideal.ofList L ≤ RingHom.ker (MvPolynomial.constantCoeff (σ := Fin m) (R := K)) := by
    apply Ideal.span_le.mpr
    intro p hp
    obtain ⟨d, hd, hhom⟩ := hpos p hp
    apply RingHom.mem_ker.mpr
    rw [MvPolynomial.constantCoeff_eq]
    exact hhom.coeff_eq_zero 0 (by simpa using Nat.ne_of_lt hd)
  have hOne : (1 : MvPolynomial (Fin m) K) ∈ Ideal.ofList L := heq ▸ Submodule.mem_top
  have hz := RingHom.mem_ker.mp (hcontain hOne)
  simp at hz

theorem regular_fullForms (m B : ℕ) (hB : m ≤ B) :
    IsRegular (MvPolynomial (Fin m) K) (fullForms K m B) := by
  apply regular_of_positive_forms K _ (weakly_regular_fullForms K m B hB)
  intro p hp
  obtain ⟨j, rfl⟩ := (descending_member _ _).mp hp
  exact remainder_positive K hB j

theorem regular_tail_and_first_variable (m B : ℕ) (hB : m ≤ B) :
    IsRegular (MvPolynomial (Fin (m + 1)) K) (tailForms K m (B + 1) ++ [MvPolynomial.X 0]) := by
  have htail := weakList_tail_adjoin_first K m B hB (weakly_regular_fullForms K m B hB)
  apply regular_of_positive_forms K _
  · rw [weakList_snoc, tailForms_ideal]
    exact htail
  · intro p hp
    rcases List.mem_append.mp hp with hT | hlast
    · obtain ⟨j, rfl⟩ := (descending_member _ _).mp hT
      exact remainder_positive K (by omega) j.succ
    · obtain rfl : p = MvPolynomial.X 0 := List.mem_singleton.mp hlast
      exact ⟨m + 1, by omega,
        MvPolynomial.isWeightedHomogeneous_X (R := K) (coefficientWeight (m + 1)) 0⟩

theorem universal_colon_unconditional (m B : ℕ) (hB : m ≤ B) :
    (remainderIdeal (universalDivisor K (m + 1)) (m + 1) (B + 1)).colon
        ({MvPolynomial.X 0} : Set (MvPolynomial (Fin (m + 1)) K)) =
      remainderIdeal (universalDivisor K (m + 1)) (m + 1) B :=
  universal_colon_step K m B (universal_tail_injective K m B hB)

theorem universal_colon_power_unconditional (m b q : ℕ) :
    let I (r : ℕ) := remainderIdeal (universalDivisor K (m + 1)) (m + 1) (m + 1 + r)
    (I b).colon ({(MvPolynomial.X 0) ^ q} : Set (MvPolynomial (Fin (m + 1)) K)) =
      if q ≤ b then I (b - q) else ⊤ := by
  apply universal_colon_powers K m b q
  intro B hB
  exact universal_tail_injective K m B (by omega)

end RemainderLists
end WeightedRegular

/-! # Weighted Hilbert series and Gaussian polynomials -/

namespace WeightedHilbert

open Polynomial

noncomputable def gaussian (m c : ℕ) : ℤ[X] :=
  match m, c with
  | 0, _ => 1
  | _ + 1, 0 => 1
  | m + 1, c + 1 => gaussian m (c + 1) + X ^ (m + 1) * gaussian (m + 1) c
termination_by m + c

@[simp] theorem gaussian_zero_left (c : ℕ) : gaussian 0 c = 1 := by rw [gaussian]
@[simp] theorem gaussian_zero_right (m : ℕ) : gaussian m 0 = 1 := by cases m <;> rw [gaussian]

theorem gaussian_step (m c : ℕ) :
    gaussian (m + 1) (c + 1) = gaussian m (c + 1) + X ^ (m + 1) * gaussian (m + 1) c := by
  rw [gaussian]

noncomputable def factors (start : ℕ) : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => factors start n * (1 - X ^ (start + n))

@[simp] theorem factors_zero (s : ℕ) : factors s 0 = 1 := rfl

theorem factors_push (s n : ℕ) :
    factors s (n + 1) = (1 - X ^ s) * factors (s + 1) n := by
  induction n with
  | zero => simp [factors]
  | succ n ih =>
      change factors s (n + 1) * (1 - X ^ (s + (n + 1))) =
        (1 - X ^ s) * (factors (s + 1) n * (1 - X ^ (s + 1 + n)))
      rw [ih]
      have he : s + (n + 1) = s + 1 + n := by omega
      rw [he]
      ring

theorem gaussian_product (m c : ℕ) :
    factors 1 m * gaussian m c = factors (c + 1) m := by
  induction m generalizing c with
  | zero => simp
  | succ m ihm =>
      induction c with
      | zero => simp
      | succ c ihc =>
          rw [gaussian_step]
          calc
            _ = (1 - X ^ (m + 1)) * (factors 1 m * gaussian m (c + 1)) +
                X ^ (m + 1) * (factors 1 (m + 1) * gaussian (m + 1) c) := by
              simp only [factors, Nat.add_comm 1 m]
              ring
            _ = (1 - X ^ (m + 1)) * factors (c + 1 + 1) m +
                X ^ (m + 1) * ((1 - X ^ (c + 1)) * factors (c + 1 + 1) m) := by
              rw [ihm (c + 1), ihc, factors_push (c + 1) m]
            _ = _ := by
              rw [factors, show c + 1 + 1 + m = (m + 1) + (c + 1) by omega, pow_add]
              ring

theorem gaussian_eval_one (m c : ℕ) :
    (gaussian m c).eval 1 = ((m + c).choose m : ℤ) := by
  induction m generalizing c with
  | zero => simp
  | succ m ihm =>
      induction c with
      | zero => simp
      | succ c ihc =>
          rw [gaussian_step, eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul, ihm, ihc]
          rw [show m + 1 + (c + 1) = (m + c + 1) + 1 by omega, Nat.choose_succ_succ]
          push_cast
          rw [show m + (c + 1) = m + c + 1 by omega,
            show m + 1 + c = m + c + 1 by omega]

theorem gaussian_coeff_nonneg (m c n : ℕ) : 0 ≤ (gaussian m c).coeff n := by
  induction m generalizing c n with
  | zero => rw [gaussian_zero_left, coeff_one]; split <;> omega
  | succ m ihm =>
      induction c generalizing n with
      | zero => rw [gaussian_zero_right, coeff_one]; split <;> omega
      | succ c ihc =>
          rw [gaussian_step, coeff_add, coeff_X_pow_mul']
          have hm := ihm (c + 1) n
          have hc := ihc (n - (m + 1))
          split <;> omega

theorem gaussian_coeff_high (m c n : ℕ) (hn : m * c < n) :
    (gaussian m c).coeff n = 0 := by
  induction m generalizing c n with
  | zero => simp [coeff_one, show n ≠ 0 by simpa using hn.ne']
  | succ m ihm =>
      induction c generalizing n with
      | zero => simp [coeff_one, show n ≠ 0 by simpa using hn.ne']
      | succ c ihc =>
          rw [gaussian_step, coeff_add, coeff_X_pow_mul']
          have hleft : m * (c + 1) < n := by rw [Nat.succ_mul] at hn; omega
          rw [ihm _ _ hleft, zero_add]
          split
          · apply ihc
            rw [Nat.mul_succ] at hn
            omega
          · rfl

theorem gaussian_coeff_top (m c : ℕ) : (gaussian m c).coeff (m * c) = 1 := by
  induction m generalizing c with
  | zero => simp
  | succ m ihm =>
      induction c with
      | zero => simp
      | succ c ihc =>
          rw [gaussian_step, coeff_add]
          have hleft : m * (c + 1) < (m + 1) * (c + 1) := by
            rw [Nat.succ_mul]
            omega
          rw [gaussian_coeff_high _ _ _ hleft, zero_add, Nat.mul_succ, coeff_X_pow_mul, ihc]

theorem gaussian_coeff_pos (m c n : ℕ) (hn : n ≤ m * c) :
    0 < (gaussian m c).coeff n := by
  induction m generalizing c n with
  | zero =>
      have hn0 : n = 0 := by simpa using hn
      simp [hn0]
  | succ m ihm =>
      induction c generalizing n with
      | zero =>
          have hn0 : n = 0 := by simpa using hn
          simp [hn0]
      | succ c ihc =>
          rw [gaussian_step, coeff_add, coeff_X_pow_mul']
          have hnon := gaussian_coeff_nonneg m (c + 1) n
          by_cases h : n ≤ m * (c + 1)
          · have hp := ihm _ _ h
            split
            · have hp' := gaussian_coeff_nonneg (m + 1) c (n - (m + 1))
              omega
            · omega
          · have hw : m + 1 ≤ n := by
              rw [Nat.mul_succ] at h
              omega
            simp only [hw, ↓reduceIte]
            have hr : n - (m + 1) ≤ (m + 1) * c := by
              rw [Nat.mul_succ] at hn
              omega
            have hp := ihc _ hr
            omega

theorem gaussian_first_zero (m c : ℕ) :
    (gaussian m c).coeff (m * c + 1) = 0 ∧
      ∀ n ≤ m * c, 0 < (gaussian m c).coeff n :=
  ⟨gaussian_coeff_high m c _ (Nat.lt_succ_self _), gaussian_coeff_pos m c⟩

theorem gaussian_coeff_sum (m c : ℕ) :
    (∑ n ∈ Finset.range (m * c + 1), (gaussian m c).coeff n) =
      ((m + c).choose m : ℤ) := by
  have hd : (gaussian m c).natDegree < m * c + 1 :=
    Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr (gaussian_coeff_high m c))
  rw [← gaussian_eval_one, eval_eq_sum_range' hd]
  simp

theorem exact_finrank {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [Module.Finite K B]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g) :
    Module.finrank K B = Module.finrank K A + Module.finrank K C := by
  have hr := g.finrank_range_add_finrank_ker
  have hfRank := (LinearEquiv.ofInjective f hf).finrank_eq
  rw [LinearMap.range_eq_top.mpr hg, finrank_top, hex.linearMap_ker_eq, ← hfRank] at hr
  omega

theorem quotient_by_linear_image_finrank {K U V : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (u : U →ₗ[K] V) (I : Submodule K V) :
    Module.finrank K (V ⧸ I) =
      Module.finrank K (U ⧸ I.comap u) +
        Module.finrank K ((V ⧸ I) ⧸ LinearMap.range (I.mkQ.comp u)) := by
  let p := I.mkQ.comp u
  have hk : LinearMap.ker p = I.comap u := by
    rw [show p = I.mkQ.comp u from rfl, LinearMap.ker_comp, Submodule.ker_mkQ]
  let f := (I.comap u).liftQ p hk.ge
  let g := (LinearMap.range p).mkQ
  have hf : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ hk.symm)
  have hg : Function.Surjective g := Submodule.mkQ_surjective _
  have hex : Function.Exact f g := by
    rw [LinearMap.exact_iff]
    change LinearMap.ker (LinearMap.range p).mkQ = LinearMap.range ((I.comap u).liftQ p hk.ge)
    rw [Submodule.ker_mkQ, Submodule.range_liftQ]
  exact exact_finrank f g hf hg hex

noncomputable def hilbertSeries (K : Type*) [Field K] (V : ℕ → Type*)
    [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)] : PowerSeries ℤ :=
  PowerSeries.mk (fun n => (Module.finrank K (V n) : ℤ))

theorem hilbertSeries_congr {K : Type*} [Field K] {A B : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)]
    (e : ∀ n, A n ≃ₗ[K] B n) : hilbertSeries K A = hilbertSeries K B := by
  apply PowerSeries.ext
  intro n
  simp only [hilbertSeries, PowerSeries.coeff_mk, (e n).finrank_eq]

theorem shifted_hilbert_exact {K : Type*} [Field K] {A B C : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    [∀ n, Module.Finite K (B n)] (w : ℕ)
    (f : ∀ n, A n →ₗ[K] B (n + w)) (g : ∀ n, B n →ₗ[K] C n)
    (hf : ∀ n, Function.Injective (f n)) (hg : ∀ n, Function.Surjective (g n))
    (hex : ∀ n, Function.Exact (f n) (g (n + w)))
    (hlow : ∀ n, n < w → Function.Injective (g n)) :
    hilbertSeries K C = hilbertSeries K B - PowerSeries.X ^ w * hilbertSeries K A := by
  apply PowerSeries.ext
  intro n
  rw [map_sub, PowerSeries.coeff_X_pow_mul']
  by_cases hn : w ≤ n
  · simp only [hn, ↓reduceIte, hilbertSeries, PowerSeries.coeff_mk]
    have he := Nat.sub_add_cancel hn
    have hr := exact_finrank (f (n - w)) (g (n - w + w)) (hf _) (hg _) (hex _)
    rw [he] at hr
    omega
  · simp only [hn, ↓reduceIte, sub_zero, hilbertSeries, PowerSeries.coeff_mk]
    have hbij := LinearEquiv.ofBijective (g n) ⟨hlow n (Nat.lt_of_not_ge hn), hg n⟩
    rw [hbij.finrank_eq]

theorem homogeneous_nonzero_divisor_series {K : Type*} [Field K] {A C : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    [∀ n, Module.Finite K (A n)] (w : ℕ)
    (multiply : ∀ n, A n →ₗ[K] A (n + w)) (project : ∀ n, A n →ₗ[K] C n)
    (hi : ∀ n, Function.Injective (multiply n)) (hs : ∀ n, Function.Surjective (project n))
    (hex : ∀ n, Function.Exact (multiply n) (project (n + w)))
    (hlow : ∀ n, n < w → Function.Injective (project n)) :
    hilbertSeries K C = (1 - PowerSeries.X ^ w) * hilbertSeries K A := by
  rw [shifted_hilbert_exact w multiply project hi hs hex hlow]
  ring

noncomputable def geometricWeight (w : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => if w ∣ n then 1 else 0)

theorem geometricWeight_inverse (w : ℕ) (hw : 0 < w) :
    (1 - PowerSeries.X ^ w) * geometricWeight w = 1 := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_one]
  simp only [geometricWeight, PowerSeries.coeff_mk]
  by_cases hn : w ≤ n
  · have hn0 : n ≠ 0 := by omega
    have hid : w ∣ n ↔ w ∣ n - w := by
      constructor
      · intro hh
        exact Nat.dvd_sub hh (dvd_refl w)
      · intro hh
        simpa only [Nat.sub_add_cancel hn] using Nat.dvd_add hh (dvd_refl w)
    by_cases hd : w ∣ n
    · have hsmall := hid.mp hd
      simp [hn, hn0, hd, hsmall]
    · have hsmall : ¬ w ∣ n - w := fun ha => hd (hid.mpr ha)
      simp [hn, hn0, hd, hsmall]
  · by_cases hz : n = 0
    · subst n
      simp [hn]
    · have hnot : ¬ w ∣ n := fun h => hn (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h)
      simp [hn, hz, hnot]

noncomputable def ambientSeries : ℕ → PowerSeries ℤ
  | 0 => 1
  | n + 1 => ambientSeries n * geometricWeight (n + 1)

def vectorWeight {m : ℕ} (a : Fin m → ℕ) : ℕ := ∑ i, (i.val + 1) * a i

abbrev WeightVector (m n : ℕ) := {a : Fin m → ℕ // vectorWeight a = n}
abbrev WeightExponent (w n : ℕ) := {e : ℕ // w * e = n}

theorem vectorWeight_snoc {m : ℕ} (a : Fin m → ℕ) (e : ℕ) :
    vectorWeight (Fin.snoc a e) = vectorWeight a + (m + 1) * e := by
  unfold vectorWeight
  rw [Fin.sum_univ_castSucc]
  simp

instance finite_weightVector (m n : ℕ) : Finite (WeightVector m n) := by
  have hbound (a : WeightVector m n) (i : Fin m) : a.val i < n + 1 := by
    have hle : (i.val + 1) * a.val i ≤ vectorWeight a.val :=
      Finset.single_le_sum (f := fun j : Fin m => (j.val + 1) * a.val j)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hmul : a.val i ≤ (i.val + 1) * a.val i :=
      Nat.le_mul_of_pos_left _ (show 0 < i.val + 1 by omega)
    rw [a.property] at hle
    omega
  let f (a : WeightVector m n) (i : Fin m) : Fin (n + 1) := ⟨a.val i, hbound a i⟩
  apply Finite.of_injective f
  intro a b hab
  apply Subtype.ext
  funext i
  exact congrArg (fun z : Fin m → Fin (n + 1) => (z i).val) hab

instance finite_weightExponent (w n : ℕ) [NeZero w] : Finite (WeightExponent w n) := by
  have hw : 0 < w := Nat.pos_of_ne_zero (NeZero.ne w)
  let f (e : WeightExponent w n) : Fin (n + 1) :=
    ⟨e, by
      have h := Nat.le_mul_of_pos_left e.val hw
      rw [e.property] at h
      omega⟩
  apply Finite.of_injective f
  intro a b hab
  exact Subtype.ext (congrArg Fin.val hab)

theorem card_weightExponent (w n : ℕ) [NeZero w] :
    (Nat.card (WeightExponent w n) : ℤ) = if w ∣ n then 1 else 0 := by
  classical
  have hw : 0 < w := Nat.pos_of_ne_zero (NeZero.ne w)
  by_cases hd : w ∣ n
  · obtain ⟨e, he⟩ := hd
    let e₀ : WeightExponent w n := ⟨e, he.symm⟩
    let _ : Unique (WeightExponent w n) := {
      default := e₀
      uniq := fun a => Subtype.ext (Nat.eq_of_mul_eq_mul_left hw (a.property.trans he))
    }
    simp [show w ∣ n from ⟨e, he⟩]
  · let _ : IsEmpty (WeightExponent w n) := ⟨fun a => hd ⟨a, a.property.symm⟩⟩
    simp [hd]

private theorem split_pair_heq {m w l r l' r' : ℕ}
    (hl : l = l') (hr : r = r') (a : WeightVector m l) (b : WeightExponent w r)
    (a' : WeightVector m l') (b' : WeightExponent w r')
    (ha : a.val = a'.val) (hb : b.val = b'.val) : HEq (a, b) (a', b') := by
  subst l'
  subst r'
  exact heq_of_eq (Prod.ext (Subtype.ext ha) (Subtype.ext hb))

noncomputable def weightVectorSplit (m n : ℕ) :
    WeightVector (m + 1) n ≃
      Σ p : ↑(Finset.antidiagonal n),
        WeightVector m p.val.1 × WeightExponent (m + 1) p.val.2 where
  toFun a := by
    let v (i : Fin m) := a.val i.castSucc
    let e := a.val (Fin.last m)
    have hsnoc : Fin.snoc v e = a.val := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [e]
      · intro j
        simp [v]
    have hdegree : vectorWeight v + (m + 1) * e = n := by
      rw [← vectorWeight_snoc, hsnoc, a.property]
    exact ⟨⟨(vectorWeight v, (m + 1) * e), Finset.mem_antidiagonal.mpr hdegree⟩,
      ⟨v, rfl⟩, ⟨e, rfl⟩⟩
  invFun a := by
    refine ⟨Fin.snoc a.2.1.val a.2.2.val, ?_⟩
    rw [vectorWeight_snoc, a.2.1.property, a.2.2.property]
    exact Finset.mem_antidiagonal.mp a.1.property
  left_inv a := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv a := by
    obtain ⟨⟨⟨l, r⟩, hp⟩, ⟨v, hv⟩, ⟨e, he⟩⟩ := a
    dsimp at hv he
    subst l
    subst r
    have hsplit : (fun i : Fin m => (Fin.snoc (α := fun _ => ℕ) v e) i.castSucc) = v := by
      funext i; simp
    have hlast : (Fin.snoc (α := fun _ => ℕ) v e) (Fin.last m) = e := by simp
    have hleft := congrArg vectorWeight hsplit
    have hright := congrArg ((m + 1) * ·) hlast
    refine Sigma.ext ?_ ?_
    · exact Subtype.ext (Prod.ext hleft hright)
    · exact split_pair_heq hleft hright _ _ _ _ hsplit hlast

theorem ambient_coeff_weightVector (m n : ℕ) :
    PowerSeries.coeff n (ambientSeries m) = (Nat.card (WeightVector m n) : ℤ) := by
  classical
  induction m generalizing n with
  | zero =>
      rw [ambientSeries, PowerSeries.coeff_one]
      by_cases hn : n = 0
      · subst n
        let _ : Unique (WeightVector 0 0) := {
          default := ⟨fun i => Fin.elim0 i, by simp [vectorWeight]⟩
          uniq := fun a => Subtype.ext (funext fun i => Fin.elim0 i)
        }
        simp
      · let _ : IsEmpty (WeightVector 0 n) := ⟨fun a => hn (by simpa [vectorWeight] using a.property.symm)⟩
        simp [hn]
  | succ m ih =>
      rw [ambientSeries, PowerSeries.coeff_mul, Nat.card_congr (weightVectorSplit m n), Nat.card_sigma]
      rw [← Finset.sum_attach]
      push_cast
      apply Finset.sum_congr rfl
      intro a _
      rw [ih, geometricWeight, PowerSeries.coeff_mk, Nat.card_prod, Nat.cast_mul, card_weightExponent]

theorem mvPolynomial_hilbert_ambient (K : Type*) [Field K] (m : ℕ) :
    hilbertSeries K (fun n =>
      MvPolynomial.weightedHomogeneousSubmodule K (fun i : Fin m => i.val + 1) n) =
        ambientSeries m := by
  apply PowerSeries.ext
  intro n
  rw [hilbertSeries, PowerSeries.coeff_mk, ambient_coeff_weightVector]
  congr 1
  let w (i : Fin m) : ℕ := i.val + 1
  change Module.finrank K (MvPolynomial.weightedHomogeneousSubmodule K w n) =
    Nat.card (WeightVector m n)
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank K (MvPolynomial.restrictSupport K {a | Finsupp.weight w a = n}) =
    Nat.card (WeightVector m n)
  rw [Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport K _)]
  apply Nat.card_congr
  apply Finsupp.equivFunOnFinite.subtypeEquiv
  intro a
  have he : Finsupp.weight w a = vectorWeight (Finsupp.equivFunOnFinite a) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [vectorWeight, w, mul_comm]
  exact iff_of_eq (congrArg (· = n) he)


theorem ambientSeries_inverse (m : ℕ) :
    (factors 1 m : PowerSeries ℤ) * ambientSeries m = 1 := by
  induction m with
  | zero => simp [ambientSeries]
  | succ m ih =>
      simp only [factors, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_pow, Polynomial.coe_X, Nat.add_comm 1 m, ambientSeries]
      calc
        _ = ((factors 1 m : PowerSeries ℤ) * ambientSeries m) *
            ((1 - PowerSeries.X ^ (m + 1)) * geometricWeight (m + 1)) := by ring
        _ = 1 := by rw [ih, geometricWeight_inverse _ (Nat.zero_lt_succ _), one_mul]

theorem weighted_quotient_product (first m : ℕ) (H : ℕ → PowerSeries ℤ)
    (hstep : ∀ j < m, H (j + 1) = (1 - PowerSeries.X ^ (first + j)) * H j) :
    H m = (factors first m : PowerSeries ℤ) * H 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [hstep m (Nat.lt_succ_self m),
        ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))]
      simp only [factors, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_pow, Polynomial.coe_X]
      ring

theorem weighted_quotient_gaussian (m c : ℕ) (H : ℕ → PowerSeries ℤ)
    (hbase : H 0 = ambientSeries m)
    (hstep : ∀ j < m, H (j + 1) = (1 - PowerSeries.X ^ (c + 1 + j)) * H j) :
    H m = (gaussian m c : PowerSeries ℤ) := by
  have hp := congrArg (fun p : ℤ[X] => (p : PowerSeries ℤ)) (gaussian_product m c)
  simp only [Polynomial.coe_mul] at hp
  rw [weighted_quotient_product (c + 1) m H hstep, hbase, ← hp]
  calc
    _ = (gaussian m c : PowerSeries ℤ) * ((factors 1 m : PowerSeries ℤ) * ambientSeries m) := by ring
    _ = _ := by rw [ambientSeries_inverse, mul_one]

theorem graded_regular_quotient_gaussian {K : Type*} [Field K] (m c : ℕ)
    (V : ℕ → ℕ → Type*)
    [∀ j n, AddCommGroup (V j n)] [∀ j n, Module K (V j n)]
    [∀ j n, Module.Finite K (V j n)]
    (e : ∀ n, V 0 n ≃ₗ[K]
      MvPolynomial.weightedHomogeneousSubmodule K (fun i : Fin m => i.val + 1) n)
    (u : ∀ j n, V j n →ₗ[K] V j (n + (c + 1 + j)))
    (p : ∀ j n, V j n →ₗ[K] V (j + 1) n)
    (hinj : ∀ j < m, ∀ n, Function.Injective (u j n))
    (hsurj : ∀ j < m, ∀ n, Function.Surjective (p j n))
    (hex : ∀ j < m, ∀ n, Function.Exact (u j n) (p j (n + (c + 1 + j))))
    (hlow : ∀ j < m, ∀ n < c + 1 + j, Function.Injective (p j n)) :
    hilbertSeries K (V m) = (gaussian m c : PowerSeries ℤ) := by
  apply weighted_quotient_gaussian m c (fun j => hilbertSeries K (V j))
  · exact (hilbertSeries_congr e).trans (mvPolynomial_hilbert_ambient K m)
  · intro j hj
    exact homogeneous_nonzero_divisor_series (c + 1 + j) (u j) (p j)
      (hinj j hj) (hsurj j hj) (hex j hj) (hlow j hj)

noncomputable def colonSeries (m c q : ℕ) : PowerSeries ℤ :=
  if q ≤ c then (gaussian m (c - q) : PowerSeries ℤ) else 0

noncomputable def powerQuotientSeries (m c q : ℕ) : PowerSeries ℤ :=
  (gaussian m c : PowerSeries ℤ) - PowerSeries.X ^ (m * q) * colonSeries m c q

theorem power_quotient_unsaturated (m c q : ℕ) (hq : q ≤ c) :
    powerQuotientSeries m c q =
      (gaussian m c : PowerSeries ℤ) - PowerSeries.X ^ (m * q) * (gaussian m (c - q) : PowerSeries ℤ) := by
  simp [powerQuotientSeries, colonSeries, hq]

theorem power_quotient_zero (m c : ℕ) : powerQuotientSeries m c 0 = 0 := by
  simp [powerQuotientSeries, colonSeries]

theorem power_quotient_saturated (m c q : ℕ) (hq : c < q) :
    powerQuotientSeries m c q = (gaussian m c : PowerSeries ℤ) := by
  simp [powerQuotientSeries, colonSeries, Nat.not_le.mpr hq]

theorem first_power_quotient (m c : ℕ) :
    powerQuotientSeries (m + 1) c 1 = (gaussian m c : PowerSeries ℤ) := by
  cases c with
  | zero => rw [power_quotient_saturated _ _ _ Nat.zero_lt_one]; simp
  | succ c =>
      have h : 1 ≤ c + 1 := Nat.succ_pos _
      rw [power_quotient_unsaturated _ _ _ h, Nat.mul_one, Nat.add_sub_cancel,
        gaussian_step]
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
      ring

theorem power_quotient_from_graded_exact {K : Type*} [Field K] {A B C : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    [∀ n, Module.Finite K (B n)] (m c q : ℕ)
    (f : ∀ n, A n →ₗ[K] B (n + m * q)) (g : ∀ n, B n →ₗ[K] C n)
    (hf : ∀ n, Function.Injective (f n)) (hg : ∀ n, Function.Surjective (g n))
    (hex : ∀ n, Function.Exact (f n) (g (n + m * q)))
    (hlow : ∀ n, n < m * q → Function.Injective (g n))
    (hB : hilbertSeries K B = (gaussian m c : PowerSeries ℤ))
    (hA : hilbertSeries K A = colonSeries m c q) :
    hilbertSeries K C = powerQuotientSeries m c q := by
  rw [shifted_hilbert_exact (m * q) f g hf hg hex hlow, hB, hA, powerQuotientSeries]

theorem hilbertSeries_zero_of_subsingleton {K : Type*} [Field K] {A : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    (h : ∀ n, Subsingleton (A n)) : hilbertSeries K A = 0 := by
  apply PowerSeries.ext
  intro n
  let _ := h n
  have hrank : Module.finrank K (A n) = 0 := Module.finrank_zero_of_subsingleton
  simp [hilbertSeries, hrank]

theorem power_quotient_from_colon_components {K : Type*} [Field K] {R : Type*}
    [CommRing R] (Q : Ideal R → ℕ → Type*)
    [∀ I n, AddCommGroup (Q I n)] [∀ I n, Module K (Q I n)]
    [∀ I n, Module.Finite K (Q I n)] (I : ℕ → Ideal R) (u : R) (m c q : ℕ) :
    let J := (I c).colon ({u ^ q} : Set R)
    let T := I c ⊔ Ideal.span {u ^ q}
    ∀ (f : ∀ n, Q J n →ₗ[K] Q (I c) (n + m * q))
      (g : ∀ n, Q (I c) n →ₗ[K] Q T n),
      (∀ n, Function.Injective (f n)) →
      (∀ n, Function.Surjective (g n)) →
      (∀ n, Function.Exact (f n) (g (n + m * q))) →
      (∀ n, n < m * q → Function.Injective (g n)) →
      (∀ b ≤ c, hilbertSeries K (Q (I b)) = (gaussian m b : PowerSeries ℤ)) →
      (J = if q ≤ c then I (c - q) else ⊤) →
      (∀ n, Subsingleton (Q ⊤ n)) →
      hilbertSeries K (Q T) = powerQuotientSeries m c q := by
  dsimp only
  intro f g hf hg hex hlow hH hcolon hunit
  have hA : hilbertSeries K (Q ((I c).colon ({u ^ q} : Set R))) = colonSeries m c q := by
    by_cases hq : q ≤ c
    · have hJ : (I c).colon ({u ^ q} : Set R) = I (c - q) :=
        hcolon.trans (by simp [hq])
      have he := (congrArg (fun J : Ideal R => hilbertSeries K (Q J)) hJ).trans
        (hH (c - q) (Nat.sub_le c q))
      simpa only [colonSeries, hq, ↓reduceIte] using he
    · have hJ : (I c).colon ({u ^ q} : Set R) = ⊤ := hcolon.trans (by simp [hq])
      have he := (congrArg (fun J : Ideal R => hilbertSeries K (Q J)) hJ).trans
        (hilbertSeries_zero_of_subsingleton hunit)
      simpa only [colonSeries, hq, ↓reduceIte] using he
  exact power_quotient_from_graded_exact m c q f g hf hg hex hlow (hH c le_rfl) hA

end WeightedHilbert

namespace RemainderAssembly

open WeightedRemainder WeightedHilbert

variable (K : Type*) [Field K]

instance grade_finite (m n : ℕ) :
    Module.Finite K (MvPolynomial.weightedHomogeneousSubmodule K (coefficientWeight m) n) :=
  Module.Finite.iff_fg.mpr (MvPolynomial.weightedHomogeneousSubmodule_fg K
    (coefficientWeight m) (fun i => Nat.ne_of_gt (Nat.sub_pos_of_lt i.isLt)) n)

private def reverseExponents (m : ℕ) : (Fin m → ℕ) ≃ (Fin m → ℕ) where
  toFun a i := a i.rev
  invFun a i := a i.rev
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

private theorem reverse_weight (m : ℕ) (a : Fin m →₀ ℕ) :
    Finsupp.weight (coefficientWeight m) a =
      vectorWeight (fun i : Fin m => a i.rev) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  unfold vectorWeight
  calc
    _ = ∑ i : Fin m, (m - i.val) * a i := by
      simp [coefficientWeight, mul_comm]
    _ = ∑ i : Fin m, (m - i.rev.val) * a i.rev :=
      (Equiv.sum_comp Fin.revPerm (fun i : Fin m => (m - i.val) * a i)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      rw [Fin.val_rev]
      have hi := i.isLt
      omega

theorem ambient_series (m : ℕ) :
    hilbertSeries K (fun n =>
      MvPolynomial.weightedHomogeneousSubmodule K (coefficientWeight m) n) =
      ambientSeries m := by
  apply PowerSeries.ext
  intro n
  rw [hilbertSeries, PowerSeries.coeff_mk, ambient_coeff_weightVector]
  congr 1
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank K (MvPolynomial.restrictSupport K
    {a | Finsupp.weight (coefficientWeight m) a = n}) = Nat.card (WeightVector m n)
  rw [Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport K _)]
  apply Nat.card_congr
  apply (Finsupp.equivFunOnFinite.trans (reverseExponents m)).subtypeEquiv
  intro a
  exact iff_of_eq (congrArg (· = n) (reverse_weight m a))

end RemainderAssembly

/-! Degreewise multiplication and projection on weighted polynomial quotients. -/

namespace WeightedQuotient
noncomputable section

open MvPolynomial

variable {K σ : Type*} [Field K]
variable (w : σ → ℕ)

abbrev component (w : σ → ℕ) (n : ℕ) := weightedHomogeneousSubmodule K w n

def cut (I : Ideal (MvPolynomial σ K)) (n : ℕ) : Submodule K (component (K := K) w n) :=
  (I.restrictScalars K).comap (component (K := K) w n).subtype

abbrev piece (I : Ideal (MvPolynomial σ K)) (n : ℕ) := (component (K := K) w n) ⧸ cut w I n

noncomputable def pieceBotEquiv (n : ℕ) :
    piece w (⊥ : Ideal (MvPolynomial σ K)) n ≃ₗ[K] component (K := K) w n := by
  apply Submodule.quotEquivOfEqBot
  ext x
  change (x.val = 0) ↔ x = 0
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

def componentClosed (I : Ideal (MvPolynomial σ K)) : Prop :=
  ∀ ⦃p : (MvPolynomial σ K)⦄, p ∈ I → ∀ n : ℕ, weightedHomogeneousComponent w n p ∈ I

def times (f : (MvPolynomial σ K)) {k : ℕ} (hf : f.IsWeightedHomogeneous w k) (n : ℕ) :
    component (K := K) w n →ₗ[K] component (K := K) w (n+k) where
  toFun x := ⟨x.val*f, x.property.mul hf⟩
  map_add' x y := Subtype.ext (add_mul x.val y.val f)
  map_smul' c x := Subtype.ext (smul_mul_assoc c x.val f)

def multiply (I : Ideal (MvPolynomial σ K)) (f : (MvPolynomial σ K)) {k : ℕ} (hf : f.IsWeightedHomogeneous w k) (n : ℕ) :
    piece w (I.colon {f}) n →ₗ[K] piece w I (n+k) :=
  (cut w (I.colon {f}) n).mapQ (cut w I (n+k)) (times w f hf n) (by
    intro x hx
    exact (Submodule.mem_colon_singleton.mp hx : x.val * f ∈ I))

def project (I : Ideal (MvPolynomial σ K)) (f : (MvPolynomial σ K)) (n : ℕ) :
    piece w I n →ₗ[K] piece w (I ⊔ Ideal.span {f}) n :=
  (cut w I n).mapQ (cut w (I ⊔ Ideal.span {f}) n) LinearMap.id (by
    intro x hx
    exact (le_sup_left : I ≤ I ⊔ Ideal.span {f}) hx)

theorem multiply_injective (I : Ideal (MvPolynomial σ K)) (f : (MvPolynomial σ K)) {k : ℕ}
    (hf : f.IsWeightedHomogeneous w k) (n : ℕ) :
    Function.Injective (multiply w I f hf n) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro y hy
  obtain ⟨x, rfl⟩ := (cut w (I.colon {f}) n).mkQ_surjective y
  change Submodule.Quotient.mk (times w f hf n x) = 0 at hy
  change Submodule.Quotient.mk x = (0 : piece w (I.colon {f}) n)
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.mem_colon_singleton.mpr (show x.val * f ∈ I from
    (Submodule.Quotient.mk_eq_zero (cut w I (n+k))).mp hy)

theorem project_surjective (I : Ideal (MvPolynomial σ K)) (f : (MvPolynomial σ K)) (n : ℕ) :
    Function.Surjective (project w I f n) := by
  intro y
  obtain ⟨x, rfl⟩ := (cut w (I ⊔ Ideal.span {f}) n).mkQ_surjective y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

theorem piece_exact (I : Ideal (MvPolynomial σ K)) (f : (MvPolynomial σ K)) {k : ℕ} (hI : componentClosed w I)
    (hf : f.IsWeightedHomogeneous w k) (n : ℕ) :
    Function.Exact (multiply w I f hf n) (project w I f (n+k)) := by
  intro y
  obtain ⟨v, rfl⟩ := (cut w I (n+k)).mkQ_surjective y
  constructor
  · intro h
    change (Submodule.Quotient.mk v : piece w (I ⊔ Ideal.span {f}) (n+k)) = 0 at h
    have hv' := (Submodule.Quotient.mk_eq_zero (cut w (I ⊔ Ideal.span {f}) (n+k))).mp h
    have hv : v.val ∈ Ideal.span {f} ⊔ I := sup_comm I _ ▸ hv'
    obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp hv
    let c : component (K := K) w n := ⟨_, weightedHomogeneousComponent_mem w a n⟩
    refine ⟨Submodule.Quotient.mk c, ?_⟩
    change (Submodule.Quotient.mk (times w f hf n c) : piece w I (n+k)) =
      Submodule.Quotient.mk v
    apply (Submodule.Quotient.eq _).mpr
    change weightedHomogeneousComponent w n a * f - v.val ∈ I
    have he := congrArg (weightedHomogeneousComponent w (n+k)) hab
    rw [map_add, weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right hf
      (Nat.le_add_left k n), Nat.add_sub_cancel, v.property.weightedHomogeneousComponent_same] at he
    rw [← he, sub_add_cancel_left]
    exact I.neg_mem (hI hb _)
  · rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := (cut w (I.colon {f}) n).mkQ_surjective x
    rw [← hx]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change a.val * f ∈ I ⊔ Ideal.span {f}
    exact (le_sup_right : Ideal.span {f} ≤ I ⊔ Ideal.span {f})
      (Ideal.mem_span_singleton'.mpr ⟨a.val, rfl⟩)


theorem project_injective_low (I : Ideal (MvPolynomial σ K)) (f : (MvPolynomial σ K)) {k : ℕ} (hI : componentClosed w I)
    (hf : f.IsWeightedHomogeneous w k) (n : ℕ) (hn : n < k) :
    Function.Injective (project w I f n) := by
  let _ : GradedRing (component (K := K) w) := MvPolynomial.weightedGradedAlgebra K w
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro y hy
  obtain ⟨v, rfl⟩ := (cut w I n).mkQ_surjective y
  change (Submodule.Quotient.mk v : piece w (I ⊔ Ideal.span {f}) n) = 0 at hy
  change (Submodule.Quotient.mk v : piece w I n) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have hv' := (Submodule.Quotient.mk_eq_zero (cut w (I ⊔ Ideal.span {f}) n)).mp hy
  have hv : v.val ∈ Ideal.span {f} ⊔ I := sup_comm I _ ▸ hv'
  obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp hv
  have hz : weightedHomogeneousComponent w n (a*f) = 0 := by
    rw [← MvPolynomial.weightedDecomposition.decompose'_apply]
    exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le (component (K := K) w) hf hn.not_ge
  have he := congrArg (weightedHomogeneousComponent w n) hab
  rw [map_add, hz, zero_add, v.property.weightedHomogeneousComponent_same] at he
  change v.val ∈ I
  exact he ▸ hI hb n

theorem colon_step (I : Ideal (MvPolynomial σ K)) (f : (MvPolynomial σ K)) {k : ℕ} (hI : componentClosed w I)
    (hf : f.IsWeightedHomogeneous w k) [∀ n, Module.Finite K (component (K := K) w n)] :
    WeightedHilbert.hilbertSeries K (piece w (I ⊔ Ideal.span {f})) =
    WeightedHilbert.hilbertSeries K (piece w I) -
      PowerSeries.X ^ k * WeightedHilbert.hilbertSeries K (piece w (I.colon {f})) :=
  WeightedHilbert.shifted_hilbert_exact k (multiply w I f hf) (project w I f)
    (multiply_injective w I f hf) (project_surjective w I f)
    (piece_exact w I f hI hf) (project_injective_low w I f hI hf)

theorem regular_step (I : Ideal (MvPolynomial σ K)) (f : (MvPolynomial σ K)) {k : ℕ} (hI : componentClosed w I)
    (hf : f.IsWeightedHomogeneous w k) (hreg : I.colon {f} = I)
    [∀ n, Module.Finite K (component (K := K) w n)] :
    WeightedHilbert.hilbertSeries K (piece w (I ⊔ Ideal.span {f})) =
      (1 - PowerSeries.X ^ k) * WeightedHilbert.hilbertSeries K (piece w I) := by
  rw [colon_step w I f hI hf, hreg, sub_mul, one_mul]

theorem pieceTop_subsingleton (n : ℕ) : Subsingleton (piece w (⊤ : Ideal (MvPolynomial σ K)) n) := by
  constructor
  intro x y
  obtain ⟨u, rfl⟩ := (cut w (⊤ : Ideal (MvPolynomial σ K)) n).mkQ_surjective x
  obtain ⟨v, rfl⟩ := (cut w (⊤ : Ideal (MvPolynomial σ K)) n).mkQ_surjective y
  exact (Submodule.Quotient.eq _).mpr (show (u-v).val ∈ (⊤ : Ideal (MvPolynomial σ K)) from trivial)

theorem hilbert_top : WeightedHilbert.hilbertSeries K (piece w (⊤ : Ideal (MvPolynomial σ K))) = 0 := by
  apply PowerSeries.ext
  intro n
  have := pieceTop_subsingleton (K := K) w n
  simp [WeightedHilbert.hilbertSeries, Module.finrank_zero_of_subsingleton]

end
end WeightedQuotient

namespace RemainderAssembly

open WeightedRemainder WeightedRegular

variable (K : Type*) [Field K]

private theorem forms_length (m B : ℕ) : (fullForms K m B).length = m := by
  simp [fullForms, descending]

private theorem form_degree (m c j : ℕ) (hj : j < (fullForms K m (m+c)).length) :
    ((fullForms K m (m+c))[j]).IsWeightedHomogeneous
      (coefficientWeight m) (c+1+j) := by
  have hjm : j < m := (forms_length K m (m+c)) ▸ hj
  let l : Fin m := ⟨m-1-j, by omega⟩
  have he : (fullForms K m (m+c))[j] = remainderCoefficient (universalDivisor K m) (m+c) l := by
    simp [fullForms, descending, List.getElem_reverse, l]
  rw [he, ← show m+c-l.val=c+1+j by dsimp [l]; omega]
  exact universal_remainder_homogeneous K _ l

/-- Multiply the one-form Hilbert identities along the actual initial segments of
the list of remainder coefficients. The list is ordered from lowest weight up. -/
private theorem assemble_regular_forms (m c : ℕ)
    (H : Ideal (MvPolynomial (Fin m) K) → PowerSeries ℤ)
    (base : H ⊥ = WeightedHilbert.ambientSeries m)
    (step : ∀ (I : Ideal (MvPolynomial (Fin m) K)) {k : ℕ} (f : MvPolynomial (Fin m) K),
      (∀ {x}, x ∈ I → ∀ n : ℕ, MvPolynomial.weightedHomogeneousComponent (coefficientWeight m) n x ∈ I) →
      f.IsWeightedHomogeneous (coefficientWeight m) k → I.colon {f} = I →
      H (I ⊔ Ideal.span {f}) = (1 - PowerSeries.X ^ k) * H I) :
    H (remainderIdeal (universalDivisor K m) m (m+c)) =
      (WeightedHilbert.gaussian m c : PowerSeries ℤ) := by
  let L := fullForms K m (m+c)
  let J (j : ℕ) := Ideal.ofList (L.take j)
  have hlen : L.length = m := forms_length K m _
  have hweak := (weakList_iff L).mp (weakly_regular_fullForms K m (m+c) (by omega))
  have hend : J m = remainderIdeal (universalDivisor K m) m (m+c) := by
    dsimp [J]
    rw [List.take_of_length_le (by omega : L.length ≤ m)]
    exact fullForms_ideal K m _
  rw [← hend]
  apply WeightedHilbert.weighted_quotient_gaussian m c (fun j => H (J j))
  · simpa [J] using base
  · intro j hj
    have hjL : j < L.length := by omega
    let f := L[j]
    have hnext : J (j+1) = J j ⊔ Ideal.span {f} := by
      simp only [J, f, List.take_succ_eq_append_getElem hjL, Ideal.ofList_append, Ideal.ofList_singleton]
    have reg : RegularAt (J j) f := hweak ⟨j,hjL⟩
    have hcolon : (J j).colon {f} = J j := by
      ext p
      rw [Submodule.mem_colon_singleton]
      change p*f ∈ J j ↔ p ∈ J j
      constructor
      · intro hp
        exact reg p (mul_comm p f ▸ hp)
      · exact fun hp => (J j).mul_mem_right f hp
    let grd := MvPolynomial.weightedHomogeneousSubmodule K (coefficientWeight m)
    let _ : GradedRing grd := MvPolynomial.weightedGradedAlgebra K (coefficientWeight m)
    have hJ : (J j).IsHomogeneous grd := by
      apply Ideal.homogeneous_span
      intro r hr
      change r ∈ L.take j at hr
      have hL : r ∈ L := (List.take_sublist (i := j) L).subset hr
      obtain ⟨a, rfl⟩ := (descending_member _ _).mp hL
      exact ⟨_, universal_remainder_homogeneous K _ a⟩
    rw [hnext]
    exact step (J j) f (fun hp n =>
      MvPolynomial.weightedHomogeneousComponent_mem_of_mem K (coefficientWeight m) hJ hp n)
      (form_degree K m c j hjL) hcolon

theorem remainder_series (m c : ℕ) :
    WeightedHilbert.hilbertSeries K (WeightedQuotient.piece (coefficientWeight m)
      (remainderIdeal (universalDivisor K m) m (m+c))) =
      (WeightedHilbert.gaussian m c : PowerSeries ℤ) := by
  apply assemble_regular_forms K m c
    (fun I => WeightedHilbert.hilbertSeries K (WeightedQuotient.piece (coefficientWeight m) I))
  · exact (WeightedHilbert.hilbertSeries_congr (fun n =>
      WeightedQuotient.pieceBotEquiv (K := K) (coefficientWeight m) n)).trans (ambient_series K m)
  · intro I k f hI hf hreg
    exact WeightedQuotient.regular_step (coefficientWeight m) I f (fun {_} hp n => hI hp n) hf hreg

end RemainderAssembly

namespace RemainderAssembly

open WeightedRemainder WeightedHilbert WeightedQuotient

variable (K : Type*) [Field K]

noncomputable abbrev remIdeal (m c : ℕ) :=
  remainderIdeal (universalDivisor K m) m (m+c)

theorem remainder_closed (m c : ℕ) :
    componentClosed (coefficientWeight m) (remIdeal K m c) := by
  let grd := MvPolynomial.weightedHomogeneousSubmodule K (coefficientWeight m)
  let _ : GradedRing grd := MvPolynomial.weightedGradedAlgebra K (coefficientWeight m)
  have hI : (remIdeal K m c).IsHomogeneous grd := by
    apply Ideal.homogeneous_span
    rintro _ ⟨j, rfl⟩
    exact ⟨_, universal_remainder_homogeneous K _ j⟩
  intro p hp n
  exact MvPolynomial.weightedHomogeneousComponent_mem_of_mem K (coefficientWeight m) hI hp n

theorem remainder_piece_dimension (m c n : ℕ) :
    (Module.finrank K (piece (coefficientWeight m) (remIdeal K m c) n) : ℤ) =
      (gaussian m c).coeff n := by
  have h := congrArg (PowerSeries.coeff (R := ℤ) n) (remainder_series K m c)
  simpa only [hilbertSeries, PowerSeries.coeff_mk, Polynomial.coeff_coe] using h

theorem quotient_power_series (d c q : ℕ) :
    hilbertSeries K (piece (coefficientWeight (d+1))
      (remIdeal K (d+1) c ⊔ Ideal.span {((MvPolynomial.X 0) ^ q)})) =
      powerQuotientSeries (d+1) c q := by
  let w := coefficientWeight (d+1)
  let f : MvPolynomial (Fin (d+1)) K := (MvPolynomial.X 0)^q
  have hf : f.IsWeightedHomogeneous w ((d+1)*q) := by
    have hx := (MvPolynomial.isWeightedHomogeneous_X (R := K) w (0 : Fin (d+1))).pow q
    simpa [f, w, coefficientWeight, Nat.mul_comm] using hx
  have hcol := WeightedRegular.universal_colon_power_unconditional K d c q
  change (remIdeal K (d+1) c).colon {f} = if q ≤ c then remIdeal K (d+1) (c-q) else ⊤ at hcol
  change hilbertSeries K (piece w (remIdeal K (d+1) c ⊔ Ideal.span {f})) = _
  have hbase : hilbertSeries K (piece w (remIdeal K (d+1) c)) = _ := remainder_series K (d+1) c
  have hsource : hilbertSeries K (piece w ((remIdeal K (d+1) c).colon {f})) = colonSeries (d+1) c q := by
    by_cases hq : q ≤ c
    · have hJ := hcol.trans (ite_eq_left hq)
      have he := (congrArg (fun J => hilbertSeries K (piece w J)) hJ).trans (remainder_series K (d+1) (c-q))
      simpa only [colonSeries, hq, ↓reduceIte] using he
    · have hJ := hcol.trans (ite_eq_right hq)
      have ht (n : ℕ) : Subsingleton (piece w (⊤ : Ideal (MvPolynomial (Fin (d+1)) K)) n) := by
        apply Submodule.Quotient.subsingleton_iff.mpr
        ext
        rfl
      have he := (congrArg (fun J => hilbertSeries K (piece w J)) hJ).trans (hilbertSeries_zero_of_subsingleton ht)
      simpa only [colonSeries, hq, ↓reduceIte] using he
  exact (colon_step w _ f (remainder_closed K _ c) hf).trans (by rw [hbase, hsource, powerQuotientSeries])

end RemainderAssembly

namespace RemainderAssembly

open WeightedRemainder WeightedHilbert WeightedQuotient
variable (K : Type*) [Field K]

theorem quotient_last_and_first_zero (m c : ℕ) :
    Module.finrank K (piece (coefficientWeight m) (remIdeal K m c) (m*c)) = 1 ∧
    (∀ n ≤ m*c, 0 < Module.finrank K (piece (coefficientWeight m) (remIdeal K m c) n)) ∧
    (∀ n > m*c, Module.finrank K (piece (coefficientWeight m) (remIdeal K m c) n) = 0) := by
  constructor
  · have h := (remainder_piece_dimension K m c (m*c)).trans (gaussian_coeff_top m c)
    exact_mod_cast h
  constructor
  · intro n hn
    have h := gaussian_coeff_pos m c n hn
    rw [← remainder_piece_dimension K m c n] at h
    exact_mod_cast h
  · intro n hn
    have h := (remainder_piece_dimension K m c n).trans (gaussian_coeff_high m c n hn)
    exact_mod_cast h

theorem sum_piece_dimensions (m c : ℕ) :
    (∑ n ∈ Finset.range (m*c+1),
      Module.finrank K (piece (coefficientWeight m) (remIdeal K m c) n)) =
      (m+c).choose m := by
  have h := gaussian_coeff_sum m c
  simp_rw [← remainder_piece_dimension K m c] at h
  exact_mod_cast h

noncomputable abbrev powerIdeal (d c q : ℕ) :=
  remIdeal K (d+1) c ⊔ Ideal.span {((MvPolynomial.X (0 : Fin (d+1))) ^ q)}

theorem power_boundaries (d c : ℕ) :
    hilbertSeries K (piece (coefficientWeight (d+1)) (powerIdeal K d c 0)) = 0 ∧
    hilbertSeries K (piece (coefficientWeight (d+1)) (powerIdeal K d c 1)) =
      (gaussian d c : PowerSeries ℤ) ∧
    (∀ q, c < q → hilbertSeries K (piece (coefficientWeight (d+1)) (powerIdeal K d c q)) =
      (gaussian (d+1) c : PowerSeries ℤ)) :=
  ⟨(quotient_power_series K d c 0).trans (power_quotient_zero _ _),
   (quotient_power_series K d c 1).trans (first_power_quotient _ _),
   fun q hq => (quotient_power_series K d c q).trans (power_quotient_saturated _ _ _ hq)⟩

end RemainderAssembly

/-! Top coefficients of an arbitrary monic scalar polynomial, after monic division. -/

namespace WeightedRemainder

open Polynomial

variable {K : Type*} [CommRing K]

noncomputable def scalarRemainderCoeff {m : ℕ} (A : K[X]) (j : Fin m) :
    MvPolynomial (Fin m) K :=
  ((A.map MvPolynomial.C) %ₘ universalDivisor K m).coeff j

theorem scalarRemainderCoeff_expand {m : ℕ} (A : K[X]) (j : Fin m) :
    scalarRemainderCoeff A j =
      ∑ k ∈ Finset.range (A.natDegree + 1),
        A.coeff k • remainderCoefficient (universalDivisor K m) k j := by
  classical
  let R := MvPolynomial (Fin m) K
  let h := universalDivisor K m
  let L : R[X] →ₗ[R] R := (lcoeff R j).comp (modByMonicHom h)
  have hd := congrArg (fun P : K[X] => L (P.map MvPolynomial.C)) A.as_sum_range_C_mul_X_pow
  change L (A.map MvPolynomial.C) = _
  calc
    _ = _ := hd
    _ = _ := by
      simp only [Polynomial.map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.C_mul', map_smul]
      change MvPolynomial.C (A.coeff k) * remainderCoefficient h k j = _
      exact MvPolynomial.C_mul'

/-- In degree D at least B-j, the remainder has just the leading contribution;
    this includes vanishing in all higher degrees. -/
theorem scalarRemainderCoeff_top_and_above [Nontrivial K] {m B : ℕ} (A : K[X]) (hA : A.Monic)
    (hdeg : A.natDegree = B) (hm : m ≤ B) (j : Fin m) (D : ℕ) (hD : B-j.val ≤ D) :
    MvPolynomial.weightedHomogeneousComponent (coefficientWeight m) D
      (scalarRemainderCoeff A j) =
    MvPolynomial.weightedHomogeneousComponent (coefficientWeight m) D
      (remainderCoefficient (universalDivisor K m) B j) := by
  classical
  rw [scalarRemainderCoeff_expand, hdeg, Finset.sum_range_succ, map_add, map_sum]
  have hlead : A.coeff B = 1 := hdeg ▸ hA.coeff_natDegree
  rw [hlead, one_smul]
  suffices (∑ k ∈ Finset.range B, MvPolynomial.weightedHomogeneousComponent
      (coefficientWeight m) D (A.coeff k • remainderCoefficient (universalDivisor K m) k j)) = 0 by
    rw [this, zero_add]
  apply Finset.sum_eq_zero
  intro k hk
  have hkb := Finset.mem_range.mp hk
  have hj := j.isLt
  rw [map_smul, (universal_remainder_homogeneous K k j).weightedHomogeneousComponent_ne D (by omega),
    smul_zero]

theorem scalarRemainderCoeff_top [Nontrivial K] {m B : ℕ} (A : K[X]) (hA : A.Monic)
    (hdeg : A.natDegree = B) (hm : m ≤ B) (j : Fin m) :
    MvPolynomial.weightedHomogeneousComponent (coefficientWeight m) (B-j.val)
      (scalarRemainderCoeff A j) = remainderCoefficient (universalDivisor K m) B j := by
  rw [scalarRemainderCoeff_top_and_above A hA hdeg hm j _ le_rfl]
  exact (universal_remainder_homogeneous K B j).weightedHomogeneousComponent_same

section SignedCoordinates

variable (K) (m : ℕ)

def elementaryWeight (j : Fin m) : ℕ := j.val+1

theorem elementaryWeight_rev (j : Fin m) :
    elementaryWeight m j.rev = coefficientWeight m j := by
  have hj := j.isLt
  simp only [elementaryWeight, coefficientWeight, Fin.val_rev]
  omega

noncomputable def signedVariable (j : Fin m) : MvPolynomial (Fin m) K :=
  MvPolynomial.C ((-1 : K) ^ (coefficientWeight m j + 1)) * MvPolynomial.X j.rev

noncomputable def signedReversal : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
  MvPolynomial.aeval (signedVariable K m)

theorem signedVariable_homogeneous (j : Fin m) :
    (signedVariable K m j).IsWeightedHomogeneous (elementaryWeight m) (coefficientWeight m j) := by
  rw [← elementaryWeight_rev m j]
  exact (MvPolynomial.isWeightedHomogeneous_X K (elementaryWeight m) j.rev).C_mul _

theorem signedReversal_monomial (d : Fin m →₀ ℕ) (k : K) :
    ((signedReversal K m) (MvPolynomial.monomial d k)).IsWeightedHomogeneous
      (elementaryWeight m) (Finsupp.weight (coefficientWeight m) d) := by
  classical
  rw [signedReversal, MvPolynomial.aeval_monomial]
  change MvPolynomial.IsWeightedHomogeneous _ (MvPolynomial.C k * _) _
  apply MvPolynomial.IsWeightedHomogeneous.C_mul
  rw [Finsupp.weight_apply]
  exact MvPolynomial.IsWeightedHomogeneous.prod d.support _ _ (fun j _ =>
    (signedVariable_homogeneous K m j).pow (d j))

theorem signedReversal_component (D : ℕ) (p : MvPolynomial (Fin m) K) :
    (signedReversal K m) (MvPolynomial.weightedHomogeneousComponent (coefficientWeight m) D p) =
    MvPolynomial.weightedHomogeneousComponent (elementaryWeight m) D ((signedReversal K m) p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial d k =>
      have h := MvPolynomial.isWeightedHomogeneous_monomial (coefficientWeight m) d k rfl
      have h' := signedReversal_monomial K m d k
      by_cases he : D = Finsupp.weight (coefficientWeight m) d
      · subst D
        rw [h.weightedHomogeneousComponent_same, h'.weightedHomogeneousComponent_same]
      · rw [h.weightedHomogeneousComponent_ne _ he, map_zero,
          h'.weightedHomogeneousComponent_ne _ he]

/-- Inverse substitution, with the sign indexed in elementary coordinates. -/
noncomputable def undoSignedReversal : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
  MvPolynomial.aeval (fun j => MvPolynomial.C ((-1 : K) ^ (elementaryWeight m j + 1)) *
    MvPolynomial.X j.rev)

theorem undo_signedReversal :
    (undoSignedReversal K m).comp (signedReversal K m) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, signedReversal, MvPolynomial.aeval_X,
    signedVariable, undoSignedReversal, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, elementaryWeight_rev, Fin.rev_rev,
    AlgHom.id_apply]
  rw [← mul_assoc, ← map_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow, map_one, one_mul]

theorem signedReversal_injective : Function.Injective (signedReversal K m) := by
  apply Function.LeftInverse.injective (g := undoSignedReversal K m)
  intro p
  exact DFunLike.congr_fun (undo_signedReversal K m) p

theorem signedReversal_undo :
    (signedReversal K m).comp (undoSignedReversal K m) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro j
  have hw : coefficientWeight m j.rev = elementaryWeight m j := by
    rw [← elementaryWeight_rev, Fin.rev_rev]
  simp only [AlgHom.comp_apply, undoSignedReversal, MvPolynomial.aeval_X,
    signedReversal, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    signedVariable, hw, Fin.rev_rev, AlgHom.id_apply]
  rw [← mul_assoc, ← map_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow, map_one, one_mul]

noncomputable def signedReversalEquiv : MvPolynomial (Fin m) K ≃ₐ[K] MvPolynomial (Fin m) K :=
  AlgEquiv.ofAlgHom (signedReversal K m) (undoSignedReversal K m)
    (signedReversal_undo K m) (undo_signedReversal K m)

noncomputable def elementaryDivisor : Polynomial (MvPolynomial (Fin m) K) :=
  (universalDivisor K m).map (signedReversal K m).toRingHom

theorem elementaryDivisor_coeff_low (j : Fin m) :
    (elementaryDivisor K m).coeff j =
      MvPolynomial.C ((-1 : K) ^ coefficientWeight m j) * MvPolynomial.X j.rev := by
  rw [elementaryDivisor, Polynomial.coeff_map, universalDivisor_coeff_low]
  change (signedReversal K m) (-MvPolynomial.X j) = _
  rw [map_neg]
  simp [signedReversal, signedVariable, pow_succ]

theorem signedReversal_remainder (A : K[X]) (j : Fin m) :
    (signedReversal K m) (scalarRemainderCoeff A j) =
      ((A.map MvPolynomial.C) %ₘ (elementaryDivisor K m)).coeff j := by
  let f := (signedReversal K m).toRingHom
  change f (((A.map MvPolynomial.C) %ₘ universalDivisor K m).coeff j) = _
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f (universalDivisor_monic K m),
    Polynomial.map_map]
  have he : f.comp (MvPolynomial.C : K →+* MvPolynomial (Fin m) K) = MvPolynomial.C := by
    apply RingHom.ext
    intro k
    exact (signedReversal K m).commutes k
  rw [he]
  rfl

/-- In elementary coordinates the top component of the literal scalar remainder
    is the signed reversal of the pure X^B remainder. -/
theorem signedRemainder_top [Nontrivial K] {B : ℕ} (A : K[X]) (hA : A.Monic)
    (hdeg : A.natDegree = B) (hm : m ≤ B) (j : Fin m) :
    MvPolynomial.weightedHomogeneousComponent (elementaryWeight m) (B-j.val)
      ((signedReversal K m) (scalarRemainderCoeff A j)) =
    (signedReversal K m) (remainderCoefficient (universalDivisor K m) B j) := by
  rw [← signedReversal_component, scalarRemainderCoeff_top A hA hdeg hm]

theorem elementaryRemainder_top_ne_zero [Nontrivial K] {n B : ℕ} (A : K[X]) (hA : A.Monic)
    (hdeg : A.natDegree = B) (hB : n+1 ≤ B) (j : Fin (n+1)) :
    MvPolynomial.weightedHomogeneousComponent (elementaryWeight (n+1)) (B-j.val)
      (((A.map MvPolynomial.C) %ₘ elementaryDivisor K (n+1)).coeff j) ≠ 0 := by
  rw [← signedReversal_remainder, signedRemainder_top K (n+1) A hA hdeg hB]
  exact fun h => universal_remainder_nonzero K hB j
    (signedReversal_injective K (n+1) (h.trans (map_zero _).symm))

theorem elementaryRemainder_above [Nontrivial K] {B : ℕ} (A : K[X]) (hA : A.Monic)
    (hdeg : A.natDegree = B) (hm : m ≤ B) (j : Fin m) (D : ℕ) (hD : B-j.val < D) :
    MvPolynomial.weightedHomogeneousComponent (elementaryWeight m) D
      (((A.map MvPolynomial.C) %ₘ elementaryDivisor K m).coeff j) = 0 := by
  rw [← signedReversal_remainder, ← signedReversal_component,
    scalarRemainderCoeff_top_and_above A hA hdeg hm j D hD.le,
    (universal_remainder_homogeneous K B j).weightedHomogeneousComponent_ne D hD.ne',
    map_zero]

end SignedCoordinates

end WeightedRemainder

namespace WeightedHilbert

/-- Every weight up to the one-dimensional last weight is occupied. -/
def occupiedThrough (f : PowerSeries ℤ) (D : ℕ) : Prop :=
  PowerSeries.coeff D f = 1 ∧ (∀ n ≤ D, 0 < PowerSeries.coeff n f) ∧
    ∀ n > D, PowerSeries.coeff n f = 0

private theorem gaussian_occupied (d c : ℕ) :
    occupiedThrough (gaussian d c) (d*c) := by
  simpa only [occupiedThrough, Polynomial.coeff_coe] using
    And.intro (gaussian_coeff_top d c) (And.intro (gaussian_coeff_pos d c) (gaussian_coeff_high d c))

theorem power_quotient_increment (d c q : ℕ) (hq : q ≤ c) :
    powerQuotientSeries (d+1) c (q+1) = powerQuotientSeries (d+1) c q +
      PowerSeries.X ^ ((d+1)*q) * (gaussian d (c-q) : PowerSeries ℤ) := by
  rw [power_quotient_unsaturated _ _ _ hq]
  obtain he | hl := eq_or_lt_of_le hq
  · subst c
    rw [power_quotient_saturated _ _ _ (by omega), Nat.sub_self]
    simp
  · rw [power_quotient_unsaturated _ _ _ (by omega)]
    have hc : c-q = (c-(q+1))+1 := by omega
    have hga := gaussian_step d (c-(q+1))
    rw [← hc] at hga
    rw [hga]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      Nat.mul_succ, pow_add]
    ring

private theorem extend_occupied {f : PowerSeries ℤ} {D a d c : ℕ}
    (hf : occupiedThrough f D) (hend : a + d*c = D+1) :
    occupiedThrough (f + PowerSeries.X ^ a * (gaussian d c : PowerSeries ℤ)) (D+1) := by
  obtain ⟨_,hpos,hzero⟩ := hf
  have ht : PowerSeries.coeff (D+1)
      (f + PowerSeries.X ^ a * (gaussian d c : PowerSeries ℤ)) = 1 := by
    rw [map_add, hzero _ (by omega), zero_add, PowerSeries.coeff_X_pow_mul']
    simp only [show a ≤ D+1 by omega, ↓reduceIte, Polynomial.coeff_coe,
      show D+1-a = d*c by omega, gaussian_coeff_top]
  refine ⟨ht, ?_, ?_⟩
  · intro n hn
    by_cases h : n = D+1
    · rw [h, ht]
      decide
    · have hp := hpos n (by omega)
      rw [map_add, PowerSeries.coeff_X_pow_mul']
      have hnon := gaussian_coeff_nonneg d c (n-a)
      split
      · rw [Polynomial.coeff_coe]
        omega
      · omega
  · intro n hn
    rw [map_add, hzero _ (by omega), zero_add, PowerSeries.coeff_X_pow_mul']
    simp only [show a ≤ n by omega, ↓reduceIte, Polynomial.coeff_coe]
    apply gaussian_coeff_high
    omega

private theorem power_occupied_before (d c j : ℕ) (hj : j ≤ c) :
    occupiedThrough (powerQuotientSeries (d+1) c (j+1)) (d*c+j) := by
  induction j with
  | zero =>
    change occupiedThrough (powerQuotientSeries (d+1) c 1) (d*c+0)
    rw [first_power_quotient, Nat.add_zero]
    exact gaussian_occupied d c
  | succ j ih =>
    rw [power_quotient_increment _ _ _ hj]
    apply extend_occupied (ih (by omega))
    rw [Nat.mul_sub, Nat.succ_mul]
    have hmul := Nat.mul_le_mul_left d hj
    omega

/-- For a positive exponent q=j+1 this includes every unsaturated and saturated case. -/
theorem power_quotient_occupied (d c j : ℕ) :
    occupiedThrough (powerQuotientSeries (d+1) c (j+1)) (d*c+min c j) := by
  by_cases hj : j ≤ c
  · rw [Nat.min_eq_right hj]
    exact power_occupied_before d c j hj
  · rw [Nat.min_eq_left (by omega), power_quotient_saturated _ _ _ (by omega), ← Nat.succ_mul]
    exact gaussian_occupied (d+1) c

end WeightedHilbert

namespace RemainderAssembly

open WeightedHilbert WeightedQuotient WeightedRemainder

theorem power_piece_zero (K : Type*) [Field K] (d c n : ℕ) :
    Module.finrank K (piece (coefficientWeight (d+1)) (powerIdeal K d c 0) n) = 0 := by
  have h := congrArg (PowerSeries.coeff (R := ℤ) n) (power_boundaries K d c).1
  simp only [hilbertSeries, PowerSeries.coeff_mk, map_zero] at h
  exact_mod_cast h

theorem power_piece_support (K : Type*) [Field K] (d c j : ℕ) :
    let V := piece (coefficientWeight (d+1)) (powerIdeal K d c (j+1))
    let D := d*c + min c j
    Module.finrank K (V D) = 1 ∧ (∀ n ≤ D, 0 < Module.finrank K (V n)) ∧
      ∀ n > D, Module.finrank K (V n) = 0 := by
  have h := power_quotient_occupied d c j
  rw [← quotient_power_series K] at h
  obtain ⟨ht,hp,hz⟩ := h
  simp only [hilbertSeries, PowerSeries.coeff_mk] at ht hp hz
  refine ⟨?_, fun n hn => ?_, fun n hn => ?_⟩
  · exact_mod_cast ht
  · exact_mod_cast hp n hn
  · exact_mod_cast hz n hn

end RemainderAssembly

/-! A finite product decomposition of the actual quotient by a homogeneous ideal. -/

namespace WeightedQuotient

noncomputable section
open MvPolynomial

variable {K σ : Type*} [Field K]
variable (w : σ → ℕ)

def takePart (n : ℕ) : (MvPolynomial σ K) →ₗ[K] component (K := K) w n :=
  (weightedHomogeneousComponent w n).codRestrict _ (fun x => weightedHomogeneousComponent_mem w x n)

def readParts (I : Ideal (MvPolynomial σ K)) (t : ℕ) : (MvPolynomial σ K) →ₗ[K] (∀ i : Fin (t+1), piece w I i) :=
  LinearMap.pi (fun i => (cut w I i.val).mkQ.comp (takePart w i.val))

theorem readParts_surjective (I : Ideal (MvPolynomial σ K)) (t : ℕ) :
    Function.Surjective (readParts w I t) := by
  classical
  intro y
  choose v hv using fun i : Fin (t+1) => (cut w I i.val).mkQ_surjective (y i)
  refine ⟨∑ j, (v j).val, ?_⟩
  funext i
  change (cut w I i.val).mkQ (takePart w i.val (∑ j, (v j).val)) = _
  rw [← hv i]
  apply congrArg
  apply Subtype.ext
  change weightedHomogeneousComponent w i.val (∑ j, (v j).val) = (v i).val
  rw [map_sum, Finset.sum_eq_single i]
  · exact (v i).property.weightedHomogeneousComponent_same
  · intro j _ hji
    exact IsWeightedHomogeneous.weightedHomogeneousComponent_ne i.val (v j).property
      (fun h => hji (Fin.ext h.symm))
  · simp

theorem readParts_ker (I : Ideal (MvPolynomial σ K)) (t : ℕ) (hI : componentClosed w I)
    (hh : ∀ n, t < n → Subsingleton (piece w I n)) :
    LinearMap.ker (readParts w I t) = I.restrictScalars K := by
  classical
  ext x
  constructor
  · intro hx
    have hall (n : ℕ) : weightedHomogeneousComponent w n x ∈ I := by
      have hz : (cut w I n).mkQ (takePart w n x) = 0 := by
        by_cases hn : n ≤ t
        · exact congrFun (show readParts w I t x = 0 from hx) ⟨n, Nat.lt_succ_of_le hn⟩
        · exact (hh n (Nat.lt_of_not_ge hn)).allEq _ _
      exact (Submodule.Quotient.mk_eq_zero (cut w I n)).mp hz
    change x ∈ I
    rw [← sum_weightedHomogeneousComponent w x,
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := w) x)]
    exact I.sum_mem fun n _ => hall n
  · intro hx
    apply (show readParts w I t x = 0 → x ∈ LinearMap.ker (readParts w I t) from id)
    funext i
    exact (Submodule.Quotient.mk_eq_zero (cut w I i.val)).mpr (hI hx i.val)

noncomputable def quotientPartsEquiv (I : Ideal (MvPolynomial σ K)) (t : ℕ) (hI : componentClosed w I)
    (hh : ∀ n, t < n → Subsingleton (piece w I n)) :
    ((MvPolynomial σ K) ⧸ I) ≃ₗ[K] (∀ i : Fin (t+1), piece w I i) := by
  let _ : ∀ i : Fin (t+1), Module K (piece w I i) := fun i =>
    inferInstanceAs (Module K ((component (K := K) w i.val) ⧸ cut w I i.val))
  let _ : Module K (∀ i : Fin (t+1), piece w I i) :=
    Pi.module (Fin (t+1)) (fun i => piece w I i.val) K
  let a : (MvPolynomial σ K) →ₗ[K] ((MvPolynomial σ K) ⧸ I) := (Ideal.Quotient.mkₐ K I).toLinearMap
  have ha : Function.Surjective a := Ideal.Quotient.mk_surjective
  have hk : LinearMap.ker a = I.restrictScalars K := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  let b : (MvPolynomial σ K) →ₗ[K] (∀ i : Fin (t+1), piece w I i) := readParts w I t
  have he : LinearMap.ker a = LinearMap.ker b := hk.trans (readParts_ker w I t hI hh).symm
  let e := Submodule.quotEquivOfEq (LinearMap.ker a) (LinearMap.ker b) he
  have hb : Function.Surjective b := readParts_surjective w I t
  let out := LinearMap.quotKerEquivOfSurjective (M₂ := ∀ i : Fin (t+1), piece w I i) b hb
  exact ((a.quotKerEquivOfSurjective ha).symm.trans e).trans out

theorem finrank_of_gaussian (I : Ideal (MvPolynomial σ K)) (m c : ℕ) (hI : componentClosed w I)
    [∀ n, Module.Finite K (component (K := K) w n)]
    (hH : WeightedHilbert.hilbertSeries K (piece w I) =
      (WeightedHilbert.gaussian m c : PowerSeries ℤ)) :
    Module.finrank K ((MvPolynomial σ K) ⧸ I) = (m+c).choose m := by
  have hcoeff (n : ℕ) : (Module.finrank K (piece w I n) : ℤ) =
      (WeightedHilbert.gaussian m c).coeff n := by
    have h := congrArg (PowerSeries.coeff n) hH
    simpa [WeightedHilbert.hilbertSeries] using h
  have hh (n : ℕ) (hn : m*c < n) : Subsingleton (piece w I n) := by
    apply (show Module.finrank K (piece w I n) = 0 ↔ Subsingleton (piece w I n)
      from Module.finrank_zero_iff).mp
    have he := (hcoeff n).trans (WeightedHilbert.gaussian_coeff_high m c n hn)
    exact_mod_cast he
  let _ : ∀ i : Fin (m*c+1), Module.Free K (piece w I i) := fun i =>
    Module.Free.of_divisionRing K (piece w I i)
  let _ : ∀ i : Fin (m*c+1), Module.Finite K (piece w I i) := fun i =>
    inferInstanceAs (Module.Finite K ((component (K := K) w i.val) ⧸ cut w I i.val))
  rw [(quotientPartsEquiv w I (m*c) hI hh).finrank_eq, Module.finrank_pi_fintype]
  have hsum := WeightedHilbert.gaussian_coeff_sum m c
  rw [← Fin.sum_univ_eq_sum_range] at hsum
  simp_rw [← hcoeff] at hsum
  exact_mod_cast hsum

end
end WeightedQuotient

namespace RemainderAssembly

open WeightedRemainder MvPolynomial

variable (K : Type*) [Field K]


theorem remainder_finrank (m c : ℕ) :
    Module.finrank K (MvPolynomial (Fin m) K ⧸
      remainderIdeal (universalDivisor K m) m (m+c)) = (m+c).choose m := by
  let _ : GradedRing (MvPolynomial.weightedHomogeneousSubmodule K (coefficientWeight m)) := MvPolynomial.weightedGradedAlgebra K (coefficientWeight m)
  apply WeightedQuotient.finrank_of_gaussian (coefficientWeight m) _ m c _ (remainder_series K m c)
  apply weightedHomogeneousComponent_mem_of_mem K (coefficientWeight m)
  apply Ideal.homogeneous_span
  rintro _ ⟨j, rfl⟩
  exact ⟨_, universal_remainder_homogeneous K _ j⟩

end RemainderAssembly

namespace WeightedRemainder

open Polynomial

theorem signedReversal_pure_coeff (K : Type*) [CommRing K] (m B : ℕ) (j : Fin m) :
    signedReversalEquiv K m (remainderCoefficient (universalDivisor K m) B j) =
      remainderCoefficient (elementaryDivisor K m) B j := by
  change signedReversal K m _ = _
  simpa [scalarRemainderCoeff, remainderCoefficient] using
    signedReversal_remainder K m (X^B : K[X]) j

/-- Transport the actual defining ideal, not only its set of zeros or its series. -/
theorem signedReversal_map_remainderIdeal (K : Type*) [CommRing K] (m B : ℕ) :
    (remainderIdeal (universalDivisor K m) m B).map (signedReversalEquiv K m).toRingEquiv =
      remainderIdeal (elementaryDivisor K m) m B := by
  unfold remainderIdeal coefficientIdeal
  rw [Ideal.map_span, ← Set.range_comp]
  exact congrArg Ideal.span (congrArg Set.range (funext (signedReversal_pure_coeff K m B)))

theorem map_colon_singleton_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) (x : R) :
    (I.colon {x}).map e = (I.map e).colon {e x} := by
  ext y
  obtain ⟨z,rfl⟩ := e.surjective y
  rw [Ideal.apply_mem_of_equiv_iff, Submodule.mem_colon_singleton, Submodule.mem_colon_singleton]
  change z*x ∈ I ↔ e z * e x ∈ I.map e
  rw [← map_mul, Ideal.apply_mem_of_equiv_iff]

theorem colon_singleton_unit_mul {R : Type*} [CommRing R] (I : Ideal R) (u x : R) (hu : IsUnit u) :
    I.colon {u*x} = I.colon {x} := by
  ext r
  simp only [Submodule.mem_colon_singleton, smul_eq_mul]
  rw [mul_left_comm r u x, I.unit_mul_mem_iff_mem hu]

theorem elementary_colon_power (K : Type*) [Field K] (m b q : ℕ) :
    let I (r : ℕ) := remainderIdeal (elementaryDivisor K (m+1)) (m+1) (m+1+r)
    (I b).colon ({(MvPolynomial.X (Fin.last m))^q} : Set (MvPolynomial (Fin (m+1)) K)) =
      if q ≤ b then I (b-q) else ⊤ := by
  dsimp only
  let e := (signedReversalEquiv K (m+1)).toRingEquiv
  let u : MvPolynomial (Fin (m+1)) K :=
    MvPolynomial.C ((-1 : K) ^ (coefficientWeight (m+1) 0 + 1))
  have hu : IsUnit u :=
    ((isUnit_neg_one : IsUnit (-1 : K)).pow _).map MvPolynomial.C
  have hx : e ((MvPolynomial.X (0 : Fin (m+1)) : MvPolynomial (Fin (m+1)) K)^q) =
      u^q*(MvPolynomial.X (Fin.last m))^q := by
    rw [map_pow]
    change (signedReversal K (m+1) (MvPolynomial.X 0))^q = _
    simp [signedReversal, signedVariable, u, mul_pow]
  have h := congrArg (Ideal.map e) (WeightedRegular.universal_colon_power_unconditional K m b q)
  dsimp only at h
  rw [map_colon_singleton_equiv, hx, colon_singleton_unit_mul _ _ _ (hu.pow q)] at h
  change ((remainderIdeal (universalDivisor K (m+1)) (m+1) (m+1+b)).map
    (signedReversalEquiv K (m+1)).toRingEquiv).colon _ = _ at h
  rw [signedReversal_map_remainderIdeal] at h
  by_cases hq : q ≤ b
  · simpa only [ite_eq_left hq, e, signedReversal_map_remainderIdeal] using h
  · simpa only [ite_eq_right hq, Ideal.map_top] using h

end WeightedRemainder

namespace RemainderAssembly

open WeightedRemainder
variable (K : Type*) [Field K]

noncomputable def elementaryQuotientEquiv (m B : ℕ) :
    (MvPolynomial (Fin m) K ⧸ remainderIdeal (universalDivisor K m) m B) ≃ₐ[K]
    (MvPolynomial (Fin m) K ⧸ remainderIdeal (elementaryDivisor K m) m B) :=
  Ideal.quotientEquivAlg _ _ (signedReversalEquiv K m) (signedReversal_map_remainderIdeal K m B).symm

theorem elementary_finrank (m c : ℕ) :
    Module.finrank K (MvPolynomial (Fin m) K ⧸ remainderIdeal (elementaryDivisor K m) m (m+c)) =
        (m+c).choose m :=
  (elementaryQuotientEquiv K m (m+c)).toLinearEquiv.finrank_eq.symm.trans (remainder_finrank K m c)

end RemainderAssembly

/-! Transport homogeneous quotient pieces to the elementary coordinates. -/

namespace RemainderAssembly

open WeightedRemainder WeightedHilbert WeightedQuotient

variable (K : Type*) [Field K] (m : ℕ)

theorem signed_homogeneous_iff (p : (MvPolynomial (Fin m) K)) (n : ℕ) :
    ((signedReversal K m) p).IsWeightedHomogeneous (elementaryWeight m) n ↔
      p.IsWeightedHomogeneous (coefficientWeight m) n := by
  have h := signedReversal_component K m n p
  constructor
  · intro hp
    rw [hp.weightedHomogeneousComponent_same] at h
    have he := signedReversal_injective K m h
    rw [← he]
    exact MvPolynomial.weightedHomogeneousComponent_mem (coefficientWeight m) p n
  · intro hp
    rw [hp.weightedHomogeneousComponent_same] at h
    rw [h]
    exact MvPolynomial.weightedHomogeneousComponent_mem (elementaryWeight m)
      ((signedReversal K m) p) n

noncomputable def signedComponentEquiv (n : ℕ) :
    component (K := K) (coefficientWeight m) n ≃ₗ[K] component (K := K) (elementaryWeight m) n := by
  let e := (signedReversalEquiv K m).toLinearEquiv
  apply e.ofSubmodules
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (signed_homogeneous_iff K m x n).mpr hx
  · obtain ⟨x,rfl⟩ := e.surjective y
    intro hx
    exact ⟨x,(signed_homogeneous_iff K m x n).mp hx,rfl⟩

noncomputable def signedPieceEquiv (I : Ideal (MvPolynomial (Fin m) K)) (n : ℕ) :
    piece (coefficientWeight m) I n ≃ₗ[K]
      piece (elementaryWeight m) (I.map (signedReversalEquiv K m).toRingEquiv) n := by
  let e := signedComponentEquiv K m n
  apply Submodule.Quotient.equiv _ _ e
  ext y
  have hmem (x : component (K := K) (coefficientWeight m) n) :
      e x ∈ cut (elementaryWeight m) (I.map (signedReversalEquiv K m).toRingEquiv) n ↔
        x ∈ cut (coefficientWeight m) I n := by
    change (signedReversalEquiv K m).toRingEquiv x.val ∈ I.map _ ↔ x.val ∈ I
    exact Ideal.apply_mem_of_equiv_iff
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (hmem x).mpr hx
  · obtain ⟨x,rfl⟩ := e.surjective y
    intro hx
    exact ⟨x,(hmem x).mp hx,rfl⟩

theorem signed_hilbert_series (I : Ideal (MvPolynomial (Fin m) K)) :
    hilbertSeries K (piece (coefficientWeight m) I) =
      hilbertSeries K (piece (elementaryWeight m) (I.map (signedReversalEquiv K m).toRingEquiv)) :=
  hilbertSeries_congr (signedPieceEquiv K m I)

theorem elementary_remainder_series (c : ℕ) :
    hilbertSeries K (piece (elementaryWeight m) (remainderIdeal (elementaryDivisor K m) m (m+c))) =
      (gaussian m c : PowerSeries ℤ) := by
  rw [← signedReversal_map_remainderIdeal, ← signed_hilbert_series]
  exact remainder_series K m c

theorem elementary_power_span (d q : ℕ) :
    (Ideal.span {(MvPolynomial.X (0 : Fin (d+1)) : MvPolynomial (Fin (d+1)) K)^q}).map
      (signedReversalEquiv K (d+1)).toRingEquiv =
    Ideal.span {(MvPolynomial.X (Fin.last d))^q} := by
  let u : MvPolynomial (Fin (d+1)) K :=
    MvPolynomial.C ((-1 : K) ^ (coefficientWeight (d+1) 0 + 1))
  have hu : IsUnit u :=
    ((isUnit_neg_one : IsUnit (-1 : K)).pow _).map MvPolynomial.C
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span {(signedReversal K (d+1)) ((MvPolynomial.X 0)^q)} = _
  have hx : (signedReversal K (d+1)) (MvPolynomial.X 0) = u * MvPolynomial.X (Fin.last d) := by
    simp [signedReversal, signedVariable, u]
  rw [map_pow, hx, mul_pow, Ideal.span_singleton_mul_left_unit (hu.pow q)]

theorem elementary_quotient_power_series (d c q : ℕ) :
    hilbertSeries K (piece (elementaryWeight (d+1))
      (remainderIdeal (elementaryDivisor K (d+1)) (d+1) (d+1+c) ⊔
        Ideal.span {(MvPolynomial.X (Fin.last d))^q})) = powerQuotientSeries (d+1) c q := by
  rw [← signedReversal_map_remainderIdeal, ← elementary_power_span, ← Ideal.map_sup,
    ← signed_hilbert_series]
  exact quotient_power_series K d c q

end RemainderAssembly
