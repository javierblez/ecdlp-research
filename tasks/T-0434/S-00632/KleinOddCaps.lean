import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Expand

/-! # Bounded label sums on the Klein four group -/

namespace KleinCap

open Polynomial

noncomputable def geom (s : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range s, X ^ i

noncomputable def signedPoly (s : ℕ) : Polynomial ℤ :=
  (1-X)^2 * (geom s)^4

theorem geom_succ (s : ℕ) : geom (s+1) = geom s + X^s := by
  simp [geom, Finset.sum_range_succ]

theorem geom_clear (s : ℕ) : (1-X) * geom s = 1-X^s := by
  induction s with
  | zero => simp [geom]
  | succ s ih => rw [geom_succ, mul_add, ih, pow_succ]; ring

theorem P_clear (s : ℕ) : (1-X)^2 * signedPoly s = (1-X^s)^4 := by
  rw [← geom_clear, signedPoly]
  ring

theorem geom_double (s : ℕ) :
    geom (2*s) = (1+X)*(geom s).comp (X^2) := by
  induction s with
  | zero => simp [geom]
  | succ s ih =>
      rw [show 2*(s+1) = 2*s+1+1 by omega, geom_succ (2*s+1), geom_succ (2*s),
        ih, geom_succ s, add_comp, pow_comp, X_comp, ← pow_mul, pow_succ]
      ring

theorem cap_factor (s : ℕ) :
    (geom (2*s))^2 * ((geom (2*s)).comp (-X))^2 = (signedPoly s).comp (X^2) := by
  rw [geom_double, signedPoly, mul_comp, mul_comp, add_comp, one_comp, X_comp, comp_assoc,
    pow_comp, X_comp, show (-(X : Polynomial ℤ))^2 = X^2 by ring, pow_comp, pow_comp,
    sub_comp, one_comp, X_comp]
  ring

theorem geom_coeff (s k : ℕ) : (geom s).coeff k = if k < s then 1 else 0 := by
  classical
  simp [geom, coeff_X_pow]

theorem geom_degree_bound (s : ℕ) : (geom s).natDegree ≤ s-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [geom_coeff, ite_eq_right (by omega)]

theorem geom_reflect (s : ℕ) : (geom s).reflect (s-1) = geom s := by
  ext k
  rw [coeff_reflect, geom_coeff, geom_coeff]
  by_cases hk : k ≤ s-1
  · rw [revAt_le hk]
    split <;> split <;> omega
  · rw [revAt_eq_self_of_lt (by omega)]

theorem reflect_pow_bound (p : Polynomial ℤ) (N : ℕ) (h : p.natDegree ≤ N) (k : ℕ) :
    (p^k).reflect (k*N) = (p.reflect N)^k := by
  induction k with
  | zero => simp [reflect_one]
  | succ k ih =>
      rw [pow_succ, Nat.succ_mul, reflect_mul _ _ (natDegree_pow_le.trans (Nat.mul_le_mul_left k h)) h,
        ih, pow_succ]

theorem P_is_reflected (s : ℕ) (hs : 0 < s) :
    (signedPoly s).reflect (4*s-2) = signedPoly s := by
  have hd : (1-(X : Polynomial ℤ)).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  have hr : (1-(X : Polynomial ℤ)).reflect 1 = -(1-X) := by
    have he : 1-(X : Polynomial ℤ) = 1+C (-1)*X := by simp; ring
    conv_lhs => rw [he]
    rw [reflect_add, reflect_one, reflect_C_mul, reflect_one_X]
    simp
    ring
  rw [signedPoly, show 4*s-2 = 2*1+4*(s-1) by omega,
    reflect_mul _ _ (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hd))
      (natDegree_pow_le.trans (Nat.mul_le_mul_left 4 (geom_degree_bound s))),
    reflect_pow_bound _ _ hd, reflect_pow_bound _ _ (geom_degree_bound s), geom_reflect, hr]
  ring

theorem P_reflect (s k : ℕ) (hs : 0 < s) (hk : k ≤ 4*s-2) :
    (signedPoly s).coeff k = (signedPoly s).coeff (4*s-2-k) := by
  exact (congrArg (fun p : Polynomial ℤ => p.coeff k) (P_is_reflected s hs)).symm.trans
    (by rw [coeff_reflect, revAt_le hk])

theorem P_coeff_zero (s : ℕ) (hs : 0 < s) : (signedPoly s).coeff 0 = 1 := by
  have hg : (geom s).eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, geom_coeff, ite_eq_left hs]
  rw [coeff_zero_eq_eval_zero]
  simp [signedPoly, hg]

theorem P_coeff_last (s : ℕ) (hs : 0 < s) : (signedPoly s).coeff (4*s-2) = 1 := by
  rw [P_reflect s _ hs le_rfl, Nat.sub_self, P_coeff_zero s hs]

end KleinCap

namespace KleinCap

private noncomputable def linearSeries : PowerSeries ℤ :=
  PowerSeries.mk (fun n => (n : ℤ) + 1)

private noncomputable def onesSeries : PowerSeries ℤ :=
  PowerSeries.mk (fun _ => 1)

private theorem linear_inverse :
    (1-PowerSeries.X)^2 * linearSeries = 1 := by
  have step : (1-PowerSeries.X) * linearSeries = onesSeries := by
    ext n
    rw [sub_mul, one_mul, map_sub, ← pow_one PowerSeries.X,
      PowerSeries.coeff_X_pow_mul']
    simp only [linearSeries, onesSeries, PowerSeries.coeff_mk]
    split <;> omega
  have step' : (1-PowerSeries.X) * onesSeries = 1 := by
    ext n
    rw [sub_mul, one_mul, map_sub, ← pow_one PowerSeries.X,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
    simp only [onesSeries, PowerSeries.coeff_mk]
    split <;> split <;> omega
  rw [pow_two, mul_assoc, step, step']

/-- Ramp of the shifted series whose unshifted coefficients are 1,2,3,.... -/
def shiftedRamp (k a : ℕ) : ℤ :=
  if a ≤ k then ((k-a : ℕ) : ℤ)+1 else 0

private theorem coeff_shifted_linear (k a : ℕ) :
    PowerSeries.coeff k (PowerSeries.X^a * linearSeries) = shiftedRamp k a := by
  simp only [PowerSeries.coeff_X_pow_mul', linearSeries, PowerSeries.coeff_mk, shiftedRamp]

theorem coefficients_of_cleared {F : Polynomial ℤ} {s : ℕ}
    (he : (1-Polynomial.X)^2 * F = (1-Polynomial.X^s)^4) (k : ℕ) :
    F.coeff k = (k:ℤ)+1 - 4*shiftedRamp k s + 6*shiftedRamp k (2*s)
      - 4*shiftedRamp k (3*s) + shiftedRamp k (4*s) := by
  have hc := congrArg (fun p : Polynomial ℤ => (p : PowerSeries ℤ)) he
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_X] at hc
  have hseries : (F : PowerSeries ℤ) = (1-PowerSeries.X^s)^4 * linearSeries := by
    rw [← hc]
    calc
      _ = (F : PowerSeries ℤ) * 1 := (mul_one _).symm
      _ = (F : PowerSeries ℤ) * ((1-PowerSeries.X)^2 * linearSeries) :=
        congrArg (fun u => (F : PowerSeries ℤ) * u) linear_inverse.symm
      _ = _ := by ring
  have hex : (1-(PowerSeries.X : PowerSeries ℤ)^s)^4 * linearSeries =
      linearSeries - 4*(PowerSeries.X^s * linearSeries)
        + 6*(PowerSeries.X^(2*s) * linearSeries)
        - 4*(PowerSeries.X^(3*s) * linearSeries)
        + PowerSeries.X^(4*s) * linearSeries := by
    rw [Nat.mul_comm 2 s, Nat.mul_comm 3 s, Nat.mul_comm 4 s]
    simp only [pow_mul]
    ring
  have hc' := congrArg (PowerSeries.coeff k) (hseries.trans hex)
  simp only [Polynomial.coeff_coe, map_add, map_sub, PowerSeries.coeff_ofNat_mul,
    coeff_shifted_linear] at hc'
  simpa only [linearSeries, PowerSeries.coeff_mk] using hc'

theorem coeff_all (s k : ℕ) :
    (signedPoly s).coeff k = (k:ℤ)+1 - 4*shiftedRamp k s
      + 6*shiftedRamp k (2*s) - 4*shiftedRamp k (3*s) + shiftedRamp k (4*s) :=
  coefficients_of_cleared (P_clear s) k

theorem coeff_low {s k : ℕ} (hk : k < s) : (signedPoly s).coeff k = (k:ℤ)+1 := by
  have h2 : ¬ 2*s ≤ k := by omega
  have h3 : ¬ 3*s ≤ k := by omega
  have h4 : ¬ 4*s ≤ k := by omega
  simp [coeff_all, shiftedRamp, Nat.not_le.mpr hk, h2, h3, h4]

theorem coeff_middle {s k : ℕ} (hs : s ≤ k) (hk : k < 2*s) :
    (signedPoly s).coeff k = 4*(s:ℤ)-3*((k:ℤ)+1) := by
  have h3 : ¬ 3*s ≤ k := by omega
  have h4 : ¬ 4*s ≤ k := by omega
  simp only [coeff_all, shiftedRamp, hs, ite_true, Nat.not_le.mpr hk, ite_false, h3, h4,
    Nat.cast_sub hs]
  ring

end KleinCap

namespace KleinCap
open Polynomial

theorem lower_zero_test (s k : ℕ) (hs : 1 ≤ s)
    (a : ℤ) (ha : a = if k < s then ((k : ℤ)+1) else (4 : ℤ)*s-3*(k+1)) :
    a = 0 ↔ 3 ∣ s ∧ k = 4*s/3-1 := by
  by_cases h : k < s
  · rw [ha, ite_eq_left h]
    omega
  · rw [ha, ite_eq_right h]
    omega

theorem all_zero_test (s k : ℕ) (hs : 1 ≤ s) (hk : k ≤ 4*s-2) (a : ℕ → ℤ)
    (hl : ∀ i ≤ 2*s-1, a i = 0 ↔ 3 ∣ s ∧ i = 4*s/3-1)
    (hr : ∀ i ≤ 4*s-2, a i = a (4*s-2-i)) :
    a k = 0 ↔ 3 ∣ s ∧ (k = 4*s/3-1 ∨ k = 8*s/3-1) := by
  by_cases half : k ≤ 2*s-1
  · rw [hl k half]
    omega
  · rw [hr k hk, hl _ (by omega)]
    omega

theorem expanded_zeros (s n : ℕ) (hs : 1 ≤ s) (hn : n ≤ 8*s-4) (p : ℤ[X])
    (hp : ∀ k ≤ 4*s-2, p.coeff k = 0 ↔ 3 ∣ s ∧ (k = 4*s/3-1 ∨ k = 8*s/3-1)) :
    (p.comp (X^2)).coeff n = 0 ↔
      n % 2 = 1 ∨ (3 ∣ s ∧ (n = 8*s/3-2 ∨ n = 16*s/3-2)) := by
  rw [← expand_eq_comp_X_pow, coeff_expand (by decide : 0 < 2)]
  by_cases h : 2 ∣ n
  · simp only [h, ↓reduceIte]
    rw [hp _ (by omega)]
    omega
  · rw [ite_eq_right h]
    have hnodd : n % 2 = 1 := by omega
    simp [hnodd]

end KleinCap

namespace KleinCap
open Polynomial

theorem lower_actual (s k : ℕ) (hs : 1 ≤ s) (hk : k ≤ 2*s-1) :
    (signedPoly s).coeff k = 0 ↔ 3 ∣ s ∧ k = 4*s/3-1 := by
  apply lower_zero_test s k hs
  by_cases h : k < s
  · rw [ite_eq_left h]
    exact coeff_low h
  · rw [ite_eq_right h]
    exact coeff_middle (by omega) (by omega)

theorem power_substitution_classification (s n : ℕ) (hs : 1 ≤ s) (hn : n ≤ 8*s-4)
    (hr : ∀ i ≤ 4*s-2, (signedPoly s).coeff i = (signedPoly s).coeff (4*s-2-i)) :
    ((signedPoly s).comp (X^2)).coeff n = 0 ↔
      n%2=1 ∨ (3 ∣ s ∧ (n=8*s/3-2 ∨ n=16*s/3-2)) :=
  expanded_zeros s n hs hn (signedPoly s) (fun k hk =>
    all_zero_test s k hs hk _ (lower_actual s · hs) hr)

end KleinCap

namespace KleinCap

open Polynomial

noncomputable def parityGeom (s : ℕ) (b : Bool) : Polynomial ℤ :=
  ∑ j ∈ Finset.range s, X ^ (2*j + b.toNat)

theorem parityGeom_succ (s : ℕ) (b : Bool) :
    parityGeom (s+1) b = parityGeom s b + X ^ (2*s + b.toNat) := by
  simp [parityGeom, Finset.sum_range_succ]

theorem parity_partition (s : ℕ) :
    geom (2*s) = parityGeom s false + parityGeom s true := by
  induction s with
  | zero => simp [geom, parityGeom]
  | succ s ih =>
    rw [show 2*(s+1)=2*s+1+1 by omega, geom_succ, geom_succ, ih,
      parityGeom_succ, parityGeom_succ]
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
    ring

theorem parity_signed_partition (s : ℕ) :
    (geom (2*s)).comp (-X) = parityGeom s false - parityGeom s true := by
  induction s with
  | zero => simp [geom, parityGeom]
  | succ s ih =>
    rw [show 2*(s+1)=2*s+1+1 by omega, geom_succ, geom_succ, add_comp,
      add_comp, ih, X_pow_comp, X_pow_comp, parityGeom_succ, parityGeom_succ]
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero, pow_succ, pow_mul]
    ring

/-- Every allowed multiplicity has exactly one low bit and one half-index. -/
theorem digit_unique (s t : ℕ) (ht : t < 2*s) :
    ∃! a : Fin s × Bool, t = 2*a.1.val + a.2.toNat := by
  have hdiv : t/2 < s := by omega
  by_cases h : t % 2 = 0
  · refine ⟨(⟨t/2,hdiv⟩,false), ?_, ?_⟩
    · simp
      omega
    · rintro ⟨j,b⟩ hj
      cases b <;> simp at hj ⊢
      · exact Fin.ext (show j.val = t/2 by omega)
      · omega
  · refine ⟨(⟨t/2,hdiv⟩,true), ?_, ?_⟩
    · simp
      omega
    · rintro ⟨j,b⟩ hj
      cases b <;> simp at hj ⊢
      · omega
      · exact Fin.ext (show j.val = t/2 by omega)

/-- The free zero-label multiplicity and three remaining multiplicities. The
last bit d fixes the other two low bits of a profile of target (x,y). -/
noncomputable def binBranch (s : ℕ) (x y d : Bool) : Polynomial ℤ :=
  geom (2*s) * parityGeom s (x ^^ d) * parityGeom s (y ^^ d) * parityGeom s d

noncomputable def targetPoly (s : ℕ) (x y : Bool) : Polynomial ℤ :=
  binBranch s x y false + binBranch s x y true

theorem target_bits (x y b c d : Bool) :
    ((b ^^ d) = x ∧ (c ^^ d) = y) ↔ (b = (x ^^ d) ∧ c = (y ^^ d)) := by
  cases x <;> cases y <;> cases b <;> cases c <;> cases d <;> decide

def branchCount (s n : ℕ) (x y d : Bool) : ℕ :=
  ∑ j ∈ Finset.range s, ∑ c ∈ Finset.range s, ∑ b ∈ Finset.range s, ∑ a ∈ Finset.range (2*s),
    if n = a + (2*b+(x ^^ d).toNat) + (2*c+(y ^^ d).toNat) + (2*j+d.toNat) then 1 else 0

theorem branch_coeff (s n : ℕ) (x y d : Bool) :
    (binBranch s x y d).coeff n = (branchCount s n x y d : ℤ) := by
  classical
  simp only [binBranch, geom, parityGeom, Finset.mul_sum, Finset.sum_mul,
    ← pow_add, finsetSum_coeff, coeff_X_pow, branchCount, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

theorem target_coeff (s n : ℕ) (x y : Bool) :
    (targetPoly s x y).coeff n =
      (branchCount s n x y false + branchCount s n x y true : ℕ) := by
  simp [targetPoly, branch_coeff]

noncomputable def characterSum (s : ℕ) (u v : Bool) : Polynomial ℤ :=
  targetPoly s false false +
    (if u then -targetPoly s true false else targetPoly s true false) +
    (if v then -targetPoly s false true else targetPoly s false true) +
    (if u ^^ v then -targetPoly s true true else targetPoly s true true)

theorem character_polynomial (s : ℕ) (u v : Bool) :
    characterSum s u v =
      if u || v then (geom (2*s))^2 * ((geom (2*s)).comp (-X))^2 else (geom (2*s))^4 := by
  rw [parity_signed_partition s]
  cases u <;> cases v <;>
    simp [characterSum, targetPoly, binBranch, parity_partition] <;> ring

theorem coefficient_gap (s n : ℕ) :
    (targetPoly s false false).coeff n - (targetPoly s true false).coeff n =
      ((geom (2*s))^2 * ((geom (2*s)).comp (-X))^2).coeff n := by
  rw [← coeff_sub]
  apply congrArg (fun P : Polynomial ℤ => P.coeff n)
  rw [parity_signed_partition s]
  simp only [targetPoly, binBranch, Bool.false_xor, Bool.true_xor, Bool.not_false,
    Bool.not_true, parity_partition]
  ring

theorem nonzero_targets (s : ℕ) :
    targetPoly s false true = targetPoly s true false ∧
    targetPoly s true true = targetPoly s true false := by
  simp only [targetPoly, binBranch, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true]
  constructor <;> ring

theorem all_bins_equal_iff (s n : ℕ) :
    (∀ x y, (targetPoly s x y).coeff n = (targetPoly s false false).coeff n) ↔
      ((geom (2*s))^2 * ((geom (2*s)).comp (-X))^2).coeff n = 0 := by
  rw [← coefficient_gap, sub_eq_zero]
  constructor
  · exact fun h => (h true false).symm
  · intro h x y
    cases x <;> cases y <;> simp_all only [(nonzero_targets s).1, (nonzero_targets s).2]

end KleinCap

namespace KleinCap
open Polynomial

theorem even_index_zeros (s k : ℕ) (hs : 1 ≤ s) (hk : k ≤ 4*s-2) :
    (signedPoly s).coeff k = 0 ↔
      3 ∣ s ∧ (k = 4*s/3-1 ∨ k = 8*s/3-1) :=
  all_zero_test s k hs hk _ (lower_actual s · hs) (fun i hi => P_reflect s i hs hi)

theorem odd_character_vanishes (s n : ℕ) (hn : n % 2 = 1) :
    ((geom (2*s))^2 * ((geom (2*s)).comp (-X))^2).coeff n = 0 := by
  rw [cap_factor, ← expand_eq_comp_X_pow, coeff_expand (by decide : 0 < 2)]
  exact ite_eq_right (by omega)

theorem uniformity_classification (s n : ℕ) (hs : 1 ≤ s) (hn : n ≤ 4*(2*s-1)) :
    (∀ x y, (targetPoly s x y).coeff n = (targetPoly s false false).coeff n) ↔
      n % 2 = 1 ∨ (3 ∣ s ∧ (n = 8*s/3-2 ∨ n = 16*s/3-2)) := by
  rw [all_bins_equal_iff, cap_factor]
  exact power_substitution_classification s n hs (by omega) (fun i hi => P_reflect s i hs hi)

theorem uniform_counts_iff (s n : ℕ) (hs : 1 ≤ s) (hn : n ≤ 4*(2*s-1)) :
    (∀ x y, branchCount s n x y false + branchCount s n x y true =
      branchCount s n false false false + branchCount s n false false true) ↔
      n % 2 = 1 ∨ (3 ∣ s ∧ (n = 8*s/3-2 ∨ n = 16*s/3-2)) := by
  simpa only [target_coeff, Nat.cast_inj] using uniformity_classification s n hs hn

theorem fourier_inversion (s n : ℕ) :
    let A := ((geom (2*s))^4).coeff n
    let C := ((geom (2*s))^2 * ((geom (2*s)).comp (-X))^2).coeff n
    4 * (targetPoly s false false).coeff n = A + 3*C ∧
      4 * (targetPoly s true false).coeff n = A-C := by
  dsimp only
  have h := congrArg (fun p : Polynomial ℤ => p.coeff n) (character_polynomial s false false)
  simp only [characterSum, Bool.false_or, Bool.false_eq_true, ite_false, Bool.false_xor,
    coeff_add, (nonzero_targets s).1, (nonzero_targets s).2] at h
  have gap := coefficient_gap s n
  constructor <;> omega

end KleinCap
