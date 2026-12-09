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
