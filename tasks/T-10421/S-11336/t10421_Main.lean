import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# `ECDLP.R10421`: Koszul rank and Hilbert-series identity for three quartics

For three homogeneous quartics in four variables, the Koszul-complex ideal
dimension in degree `D` is

  `R(D) = 3 * C(D-1,3) - 3 * C(D-5,3) + C(D-9,3)`,

and the quotient Hilbert series is

  `(1 - t^4)^3 / (1 - t)^4 = (1 + t + t^2 + t^3)^3 / (1 - t)`.

This file proves, with no `sorry`, no custom axioms, and no `native_decide`:

* `koszul_identity`: for all `D ≥ 9`,
  `C(D+3,3) - (3*C(D-1,3) - 3*C(D-5,3) + C(D-9,3)) = 64`;
* `hilbert_series_identity`: equality of the two formal power-series
  expressions, where `PowerSeries.mk 1` is `(1 - X)⁻¹`;
* `coeff_hilbertLHS`: degree-`D` coefficient of
  `(1 - X^4)^3 * (1 - X)^{-4}` is the alternating binomial sum;
* `hilbert_coeff_eq_rank`: for `D ≥ 9`, the degree-`D` coefficient of
  `(1+X+X^2+X^3)^3/(1-X)` equals `C(D+3,3) - R(D) = 64`.

No regular-sequence hypothesis or ECDLP algorithm is claimed.
-/

namespace ECDLP.R10421

open PowerSeries

/-! ## Arithmetic lemmas for binomial coefficients of order 3 -/

lemma choose3_mul_six (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  norm_num [Nat.descFactorial] at h
  rw [← h]
  ring

lemma choose3_int (n : ℕ) :
    6 * (n.choose 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  rcases lt_or_ge n 3 with hlt | hge
  · interval_cases n <;> decide
  · have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
    have h2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]
      norm_num
    have h := choose3_mul_six n
    have h' : ((6 * n.choose 3 : ℕ) : ℤ) =
        ((n * (n - 1) * (n - 2) : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at h'
    rw [h1, h2] at h'
    linarith

lemma nat_sub_cast (D k : ℕ) (hk : k ≤ D) :
    ((D - k : ℕ) : ℤ) = (D : ℤ) - k := by
  rw [Nat.cast_sub hk]

lemma choose3_shift (D k : ℕ) (hk : k ≤ D) :
    6 * ((D - k).choose 3 : ℤ) =
      ((D : ℤ) - k) * ((D : ℤ) - k - 1) * ((D : ℤ) - k - 2) := by
  have h := choose3_int (D - k)
  rw [h]
  rw [nat_sub_cast D k hk]

lemma choose3_plus (D k : ℕ) :
    6 * ((D + k).choose 3 : ℤ) =
      ((D : ℤ) + k) * ((D : ℤ) + k - 1) * ((D : ℤ) + k - 2) := by
  have h := choose3_int (D + k)
  rw [h]
  push_cast
  ring_nf

/-- Koszul ideal dimension in degree `D` for three quartics. -/
def koszulRank (D : ℕ) : ℕ :=
  3 * (D - 1).choose 3 - 3 * (D - 5).choose 3 + (D - 9).choose 3

/-- Alternating binomial sum giving the degree-`D` coefficient of
`(1-t^4)^3/(1-t)^4`. -/
def hilbertCoeff (D : ℕ) : ℤ :=
  ((D + 3).choose 3 : ℤ) - 3 * ((D - 1).choose 3 : ℤ) +
    3 * ((D - 5).choose 3 : ℤ) - ((D - 9).choose 3 : ℤ)

/-- Criterion 2: the Koszul rank identity for all `D ≥ 9`. -/
theorem koszul_identity (D : ℕ) (hD : 9 ≤ D) :
    (D + 3).choose 3 -
      (3 * (D - 1).choose 3 - 3 * (D - 5).choose 3 +
        (D - 9).choose 3) = 64 := by
  let A : ℕ := (D + 3).choose 3
  let C1 : ℕ := (D - 1).choose 3
  let C5 : ℕ := (D - 5).choose 3
  let C9 : ℕ := (D - 9).choose 3
  let R : ℕ := 3 * C1 - 3 * C5 + C9
  have hA6 : 6 * (A : ℤ) = ((D : ℤ) + 3) * ((D : ℤ) + 2) *
      ((D : ℤ) + 1) := by
    have h := choose3_plus D 3
    change 6 * ((D + 3).choose 3 : ℤ) = _ at h ⊢
    convert h using 2 <;> ring
  have hC16 : 6 * (C1 : ℤ) = ((D : ℤ) - 1) * ((D : ℤ) - 2) *
      ((D : ℤ) - 3) := by
    have h := choose3_shift D 1 (by omega)
    change 6 * ((D - 1).choose 3 : ℤ) = _ at h ⊢
    convert h using 2 <;> ring
  have hC56 : 6 * (C5 : ℤ) = ((D : ℤ) - 5) * ((D : ℤ) - 6) *
      ((D : ℤ) - 7) := by
    have h := choose3_shift D 5 (by omega)
    change 6 * ((D - 5).choose 3 : ℤ) = _ at h ⊢
    convert h using 2 <;> ring
  have hC96 : 6 * (C9 : ℤ) = ((D : ℤ) - 9) * ((D : ℤ) - 10) *
      ((D : ℤ) - 11) := by
    have h := choose3_shift D 9 (by omega)
    change 6 * ((D - 9).choose 3 : ℤ) = _ at h ⊢
    convert h using 2 <;> ring
  have hRcast : (R : ℤ) = 3 * (C1 : ℤ) - 3 * (C5 : ℤ) + (C9 : ℤ) := by
    have hB5 : 3 * C5 ≤ 3 * C1 := by
      apply Nat.mul_le_mul_left
      apply Nat.choose_le_choose
      omega
    change ((3 * C1 - 3 * C5 + C9 : ℕ) : ℤ) = _
    rw [Nat.cast_add, Nat.cast_sub hB5]
    push_cast
    ring
  have hpoly : 6 * (A : ℤ) - 6 * ((R : ℤ)) = 384 := by
    rw [hRcast]
    have hC1_18 : 18 * (C1 : ℤ) =
        3 * (((D : ℤ) - 1) * ((D : ℤ) - 2) * ((D : ℤ) - 3)) := by
      linarith
    have hC5_18 : 18 * (C5 : ℤ) =
        3 * (((D : ℤ) - 5) * ((D : ℤ) - 6) * ((D : ℤ) - 7)) := by
      linarith
    rw [show 6 * (A : ℤ) -
          6 * (3 * (C1 : ℤ) - 3 * (C5 : ℤ) + (C9 : ℤ)) =
        6 * (A : ℤ) - (18 * (C1 : ℤ) - 18 * (C5 : ℤ) +
          6 * (C9 : ℤ)) by ring]
    rw [hA6, hC1_18, hC5_18, hC96]
    ring
  have hRle : R ≤ A := by
    have hlt_int : (R : ℤ) < (A : ℤ) := by linarith
    exact_mod_cast (le_of_lt hlt_int)
  have hcast : ((A - R : ℕ) : ℤ) = 64 := by
    rw [Nat.cast_sub hRle]
    linarith
  exact_mod_cast hcast

lemma hilbertCoeff_eq_64 (D : ℕ) (hD : 9 ≤ D) : hilbertCoeff D = 64 := by
  unfold hilbertCoeff
  have hA := choose3_plus D 3
  have h1 := choose3_shift D 1 (by omega)
  have h5 := choose3_shift D 5 (by omega)
  have h9 := choose3_shift D 9 (by omega)
  have hC1_18 : 18 * ((D - 1).choose 3 : ℤ) =
      3 * (6 * ((D - 1).choose 3 : ℤ)) := by ring
  have hC5_18 : 18 * ((D - 5).choose 3 : ℤ) =
      3 * (6 * ((D - 5).choose 3 : ℤ)) := by ring
  have hEq : 6 * (((D + 3).choose 3 : ℤ) -
      3 * ((D - 1).choose 3 : ℤ) +
      3 * ((D - 5).choose 3 : ℤ) -
      ((D - 9).choose 3 : ℤ)) =
      6 * ((D + 3).choose 3 : ℤ) -
      18 * ((D - 1).choose 3 : ℤ) +
      18 * ((D - 5).choose 3 : ℤ) -
      6 * ((D - 9).choose 3 : ℤ) := by ring
  have hmul : 6 * (((D + 3).choose 3 : ℤ) -
      3 * ((D - 1).choose 3 : ℤ) +
      3 * ((D - 5).choose 3 : ℤ) -
      ((D - 9).choose 3 : ℤ)) = 384 := by
    rw [hEq, hA, hC1_18, hC5_18, h9, h1, h5]
    ring
  linarith

/-! ## Formal power series identity and coefficient extraction -/

/-- `(1 - X^4)^3 * (1 - X)^{-4}`, where `mk 1 = (1 - X)^{-1}`. -/
noncomputable def hilbertLHS : ℤ⟦X⟧ :=
  (1 - X^4)^3 * (mk 1 : ℤ⟦X⟧)^4

/-- `(1 + X + X^2 + X^3)^3 * (1 - X)^{-1}`. -/
noncomputable def hilbertRHS : ℤ⟦X⟧ :=
  (1 + X + X^2 + X^3)^3 * (mk 1 : ℤ⟦X⟧)

lemma mk_one_pow_four :
    (mk 1 : ℤ⟦X⟧)^4 = mk (fun n => ((n + 3).choose 3 : ℤ)) := by
  simpa [add_comm] using
    (PowerSeries.mk_one_pow_eq_mk_choose_add (S := ℤ) 3)

/-- Criterion 3: formal-power-series form of
`(1-t^4)^3/(1-t)^4 = (1+t+t^2+t^3)^3/(1-t)`. -/
theorem hilbert_series_identity : hilbertLHS = hilbertRHS := by
  unfold hilbertLHS hilbertRHS
  have hX : (1 - (X : ℤ⟦X⟧)^4) =
      (1 - X) * (1 + X + X^2 + X^3) := by ring
  have hgeom : (1 - (X : ℤ⟦X⟧)) * (mk 1 : ℤ⟦X⟧) = 1 := by
    rw [mul_comm]
    exact PowerSeries.mk_one_mul_one_sub_eq_one ℤ
  rw [hX]
  calc
    ((1 - X) * (1 + X + X^2 + X^3))^3 * (mk 1 : ℤ⟦X⟧)^4 =
        ((1 - X) * (mk 1 : ℤ⟦X⟧))^3 *
          (1 + X + X^2 + X^3)^3 * (mk 1 : ℤ⟦X⟧) := by ring
    _ = (1 + X + X^2 + X^3)^3 * (mk 1 : ℤ⟦X⟧) := by
      rw [hgeom]
      ring

lemma if_three_choose4 (D : ℕ) :
    (if 4 ≤ D then 3 * ((D - 4 + 3).choose 3 : ℤ) else 0) =
      3 * ((D - 1).choose 3 : ℤ) := by
  split_ifs with h4
  · have hEq : D - 4 + 3 = D - 1 := by omega
    rw [hEq]
  · have hzero : (D - 1).choose 3 = 0 := by
      apply Nat.choose_eq_zero_of_lt
      omega
    simp [hzero]

lemma if_three_choose8 (D : ℕ) :
    (if 8 ≤ D then 3 * ((D - 8 + 3).choose 3 : ℤ) else 0) =
      3 * ((D - 5).choose 3 : ℤ) := by
  split_ifs with h8
  · have hEq : D - 8 + 3 = D - 5 := by omega
    rw [hEq]
  · have hzero : (D - 5).choose 3 = 0 := by
      apply Nat.choose_eq_zero_of_lt
      omega
    simp [hzero]

lemma if_choose12 (D : ℕ) :
    (if 12 ≤ D then ((D - 12 + 3).choose 3 : ℤ) else 0) =
      ((D - 9).choose 3 : ℤ) := by
  split_ifs with h12
  · have hEq : D - 12 + 3 = D - 9 := by omega
    rw [hEq]
  · have hzero : (D - 9).choose 3 = 0 := by
      apply Nat.choose_eq_zero_of_lt
      omega
    simp [hzero]

theorem coeff_hilbertLHS (D : ℕ) :
    PowerSeries.coeff D hilbertLHS = hilbertCoeff D := by
  unfold hilbertLHS hilbertCoeff
  rw [mk_one_pow_four]
  have hpoly : (1 - (X : ℤ⟦X⟧)^4)^3 =
      1 - 3 * X^4 + 3 * X^8 - X^12 := by ring
  rw [hpoly]
  rw [show (1 - 3 * (X : ℤ⟦X⟧)^4 + 3 * X^8 - X^12) *
        (mk (fun n => ((n + 3).choose 3 : ℤ)) : ℤ⟦X⟧) =
      (mk (fun n => ((n + 3).choose 3 : ℤ)) : ℤ⟦X⟧) -
        3 * ((X : ℤ⟦X⟧)^4 * mk (fun n => ((n + 3).choose 3 : ℤ))) +
        3 * ((X : ℤ⟦X⟧)^8 * mk (fun n => ((n + 3).choose 3 : ℤ))) -
        ((X : ℤ⟦X⟧)^12 * mk (fun n => ((n + 3).choose 3 : ℤ))) by ring]
  simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  rw [if_three_choose4 D, if_three_choose8 D, if_choose12 D]

/-- Degree-`D` coefficient identification: the coefficient of the RHS
Hilbert series equals `C(D+3,3) - R(D)` and is constant `64` for `D ≥ 9`. -/
theorem hilbert_coeff_eq_rank (D : ℕ) (hD : 9 ≤ D) :
    PowerSeries.coeff D hilbertRHS =
        ((D + 3).choose 3 : ℤ) - (koszulRank D : ℤ) ∧
      PowerSeries.coeff D hilbertRHS = 64 := by
  have hcoeff : PowerSeries.coeff D hilbertRHS = hilbertCoeff D := by
    rw [← hilbert_series_identity]
    exact coeff_hilbertLHS D
  have h64 : hilbertCoeff D = 64 := hilbertCoeff_eq_64 D hD
  have hkid := koszul_identity D hD
  have hRle : koszulRank D ≤ (D + 3).choose 3 := by
    unfold koszulRank
    omega
  have hcastNat : (((D + 3).choose 3 - koszulRank D : ℕ) : ℤ) = 64 := by
    exact_mod_cast hkid
  have hcast : ((D + 3).choose 3 : ℤ) - (koszulRank D : ℤ) = 64 := by
    rw [← Nat.cast_sub hRle]
    exact hcastNat
  refine ⟨?_, ?_⟩
  · rw [hcoeff, h64]
    exact hcast.symm
  · rw [hcoeff, h64]

end ECDLP.R10421
