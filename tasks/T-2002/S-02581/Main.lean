import Mathlib
open Finset
namespace FoldCycles
section General
variable {K : Type*} [Field K] [DecidableEq K]
def close2 (u v : K) : Prop := v * u = 1 ∧ 1 + v = 0
def close3 (u1 u2 : K) : Prop := u2 * (u1 + 1) + 1 = 0
omit [DecidableEq K] in
lemma close2_iff (u v : K) : close2 u v ↔ u = -1 ∧ v = -1 := by
  unfold close2
  constructor
  · rintro ⟨hvu, hv⟩
    have hv' : v = -1 := by linear_combination hv
    subst hv'
    have hu' : u = -1 := by linear_combination -hvu
    exact ⟨hu', rfl⟩
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring
noncomputable def closingPairs2 (U : Finset K) : Finset (K × K) := by
  classical
  exact (U.product U).filter (fun p => close2 p.1 p.2)
noncomputable def closingFirst2 (U : Finset K) : Finset K := by
  classical
  exact U.filter (fun u => ∃ v ∈ U, close2 u v)
noncomputable def closingPairs3 (U : Finset K) : Finset (K × K) := by
  classical
  exact (U.product U).filter (fun p => close3 p.1 p.2)
lemma mem_closingPairs3 {U : Finset K} {p : K × K} :
    p ∈ closingPairs3 U ↔ p.1 ∈ U ∧ p.2 ∈ U ∧ close3 p.1 p.2 := by
  classical
  unfold closingPairs3
  simp [Finset.mem_product, Finset.mem_filter, and_assoc]
lemma closingPairs2_card_of_mem (U : Finset K) (h : (-1 : K) ∈ U) :
    (closingPairs2 U).card = 1 := by
  classical
  have hset : closingPairs2 U = {((-1 : K), (-1 : K))} := by
    ext p
    simp only [closingPairs2, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hc⟩
      rcases p with ⟨a, b⟩
      have hc' := (close2_iff a b).mp hc
      exact Prod.ext hc'.1 hc'.2
    · rintro rfl
      exact ⟨Finset.mem_product.mpr ⟨h, h⟩, (close2_iff (-1) (-1)).mpr ⟨rfl, rfl⟩⟩
  rw [hset]
  simp
lemma closingFirst2_card_of_mem (U : Finset K) (h : (-1 : K) ∈ U) :
    (closingFirst2 U).card = 1 := by
  classical
  rw [Finset.card_eq_one]
  refine ⟨-1, ?_⟩
  ext u
  simp only [closingFirst2, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, v, hv, hc⟩
    exact ((close2_iff u v).mp hc).1
  · intro hu
    refine ⟨?_, ⟨(-1 : K), h, ?_⟩⟩
    · rw [hu]
      exact h
    · rw [hu]
      exact (close2_iff (-1) (-1)).mpr ⟨rfl, rfl⟩
lemma closingPairs2_card_of_not_mem (U : Finset K) (h : (-1 : K) ∉ U) :
    (closingPairs2 U).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  simp only [closingPairs2, Finset.mem_filter] at hp
  have hp1 : p.1 = -1 := ((close2_iff p.1 p.2).mp hp.2).1
  have hpU : p.1 ∈ U := (Finset.mem_product.mp hp.1).1
  rw [hp1] at hpU
  exact h hpU
end General
section Units
variable {K : Type*} [Field K] [DecidableEq K]
def U2 : Finset K := {1, -1}
def U3 (lam : K) : Finset K := {1, lam, lam ^ 2}
def U4 (i : K) : Finset K := {1, -1, i, -i}
lemma U2_card (h2 : (2 : K) ≠ 0) : (U2 : Finset K).card = 2 := by
  unfold U2
  rw [Finset.card_insert_of_notMem, Finset.card_singleton]
  simp only [Finset.mem_singleton]
  intro h
  apply h2
  linear_combination h
lemma neg_one_mem_U2 : (-1 : K) ∈ U2 := by
  simp [U2]
lemma neg_one_mem_U4 (i : K) : (-1 : K) ∈ U4 i := by
  simp [U4]
section Lam
variable [CharZero K]
def evalL (lam : K) (p : ℤ × ℤ) : K := (p.1 : K) + (p.2 : K) * lam
lemma int_norm_zero (a b : ℤ) (h : a ^ 2 - a * b + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  have h1 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by nlinarith
  have h2 : b ^ 2 = 0 := by nlinarith [sq_nonneg (2 * a - b)]
  have hb : b = 0 := by nlinarith [sq_nonneg b]
  subst hb
  have ha2 : a ^ 2 = 0 := by nlinarith
  have ha : a = 0 := by nlinarith [sq_nonneg a]
  exact ⟨ha, rfl⟩
lemma evalL_zero_iff {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) (p : ℤ × ℤ) :
    evalL lam p = 0 ↔ p.1 = 0 ∧ p.2 = 0 := by
  constructor
  · intro h
    have hp : (p.1 : K) + (p.2 : K) * lam = 0 := by simpa [evalL] using h
    have hcalc : ((p.1 : K) + (p.2 : K) * lam) * ((p.1 : K) - (p.2 : K) - (p.2 : K) * lam)
        = ((p.1 : K) ^ 2 - (p.1 : K) * (p.2 : K) + (p.2 : K) ^ 2) := by
      linear_combination -(p.2 : K) ^ 2 * hlam
    have hscalar : ((p.1 : K) ^ 2 - (p.1 : K) * (p.2 : K) + (p.2 : K) ^ 2) = 0 := by
      rw [← hcalc, hp, zero_mul]
    have hZ : p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 = 0 := by exact_mod_cast hscalar
    exact int_norm_zero p.1 p.2 hZ
  · rintro ⟨h1, h2⟩
    simp [evalL, h1, h2]
lemma evalL_sub {lam : K} (p q : ℤ × ℤ) :
    evalL lam (p.1 - q.1, p.2 - q.2) = evalL lam p - evalL lam q := by
  unfold evalL
  push_cast
  ring

lemma evalL_inj {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) {p q : ℤ × ℤ}
    (h : evalL lam p = evalL lam q) : p = q := by
  have h0 : evalL lam (p.1 - q.1, p.2 - q.2) = 0 := by
    rw [evalL_sub, h, sub_self]
  have hz := (evalL_zero_iff hlam _).mp h0
  exact Prod.ext (by omega) (by omega)
def addL (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)
def mulL (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1 - p.2 * q.2)
def EL (p q : ℤ × ℤ) : ℤ × ℤ := addL (mulL q (addL p (1, 0))) (1, 0)
lemma evalL_add {lam : K} (p q : ℤ × ℤ) : evalL lam (addL p q) = evalL lam p + evalL lam q := by
  unfold addL evalL
  push_cast
  ring
lemma evalL_mul {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) (p q : ℤ × ℤ) :
    evalL lam (mulL p q) = evalL lam p * evalL lam q := by
  unfold mulL evalL
  push_cast
  linear_combination -(p.2 : K) * (q.2 : K) * hlam
lemma evalL_one {lam : K} : evalL lam (1, 0) = 1 := by
  simp [evalL]

lemma evalL_EL {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) (p q : ℤ × ℤ) :
    evalL lam (EL p q) = evalL lam q * (evalL lam p + 1) + 1 := by
  unfold EL
  rw [evalL_add, evalL_mul hlam, evalL_add, evalL_one]
lemma evalL_close3_iff {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) (p q : ℤ × ℤ) :
    close3 (evalL lam p) (evalL lam q) ↔ EL p q = (0, 0) := by
  unfold close3
  rw [← evalL_EL hlam p q]
  constructor
  · intro h
    have hz := (evalL_zero_iff hlam (EL p q)).mp h
    exact Prod.ext hz.1 hz.2
  · intro h
    rw [h]
    simp [evalL]
def E3 : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (-1, -1)}
def E6 : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)}
def U3E (lam : K) : Finset K := E3.image (evalL lam)
def U6 (lam : K) : Finset K := E6.image (evalL lam)
lemma E3_card : E3.card = 3 := by decide
lemma E6_card : E6.card = 6 := by decide
lemma U3E_card {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) : (U3E lam).card = 3 := by
  unfold U3E
  rw [Finset.card_image_of_injOn]
  · exact E3_card
  · intro p hp q hq h
    exact evalL_inj hlam h
lemma evalL_neg1_neg1 {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) :
    evalL lam (-1, -1) = lam ^ 2 := by
  simp [evalL]
  linear_combination -hlam
lemma evalL_one_one {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) :
    evalL lam (1, 1) = -lam ^ 2 := by
  simp [evalL]
  linear_combination hlam
lemma U3_eq_image {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) : U3 lam = U3E lam := by
  classical
  ext x
  simp only [U3, U3E, E3, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Prod.exists]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, 0, by decide, by simp [evalL]⟩
    · exact ⟨0, 1, by decide, by simp [evalL]⟩
    · exact ⟨-1, -1, by decide, evalL_neg1_neg1 hlam⟩
  · rintro ⟨a, b, hp, rfl⟩
    simp only [E3, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; simp [evalL]
    · right; left; simp [evalL]
    · right; right; rw [evalL_neg1_neg1 hlam]
lemma U3_card {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) : (U3 lam).card = 3 := by
  rw [U3_eq_image hlam]
  exact U3E_card hlam
lemma U6_card {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) : (U6 lam).card = 6 := by
  unfold U6
  rw [Finset.card_image_of_injOn]
  · exact E6_card
  · intro p hp q hq h
    exact evalL_inj hlam h
lemma pairs3_E3_card : (E3.product E3 |>.filter (fun p => EL p.1 p.2 = (0, 0))).card = 2 := by decide
lemma pairs3_E6_card : (E6.product E6 |>.filter (fun p => EL p.1 p.2 = (0, 0))).card = 2 := by decide
lemma closingPairs3_imageL {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) (E : Finset (ℤ × ℤ)) :
    closingPairs3 (E.image (evalL lam)) =
      ((E.product E).filter (fun p => EL p.1 p.2 = (0, 0))).image
        (fun p => (evalL lam p.1, evalL lam p.2)) := by
  classical
  ext q
  rcases q with ⟨u1, u2⟩
  have hmempair : ∀ {p : K × K} {A : Finset K},
      p ∈ A.product A ↔ p.1 ∈ A ∧ p.2 ∈ A := by
    intro p A
    simp [Finset.mem_product]
  have hmem3 : ∀ {U : Finset K} {p : K × K},
      p ∈ closingPairs3 U ↔ p.1 ∈ U ∧ p.2 ∈ U ∧ close3 p.1 p.2 := by
    intro U p
    classical
    unfold closingPairs3
    simp [Finset.mem_product, Finset.mem_filter, and_assoc]
  constructor
  · intro h
    rw [hmem3] at h
    rcases h with ⟨hu1, hu2, hc⟩
    rw [Finset.mem_image] at hu1 hu2
    rcases hu1 with ⟨p1, hp1, rfl⟩
    rcases hu2 with ⟨p2, hp2, rfl⟩
    refine Finset.mem_image.mpr ⟨(p1, p2), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩,
      (evalL_close3_iff hlam p1 p2).mp hc⟩
  · intro h
    rw [Finset.mem_image] at h
    rcases h with ⟨⟨p1, p2⟩, hp, hpair⟩
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨hpE, hc⟩
    have hpE' : p1 ∈ E ∧ p2 ∈ E := by simpa [Finset.mem_product] using hpE
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    rw [hmem3]
    refine ⟨Finset.mem_image.mpr ⟨p1, hpE'.1, rfl⟩,
      Finset.mem_image.mpr ⟨p2, hpE'.2, rfl⟩, ?_⟩
    exact (evalL_close3_iff hlam p1 p2).mpr hc
lemma closingPairs3_card_imageL {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) (E : Finset (ℤ × ℤ)) :
    (closingPairs3 (E.image (evalL lam))).card =
      (E.product E |>.filter (fun p => EL p.1 p.2 = (0, 0))).card := by
  rw [closingPairs3_imageL hlam E]
  rw [Finset.card_image_of_injOn]
  intro p hp q hq h
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (evalL_inj hlam h.1) (evalL_inj hlam h.2)
lemma U3_pairs3_card {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) :
    (closingPairs3 (U3 lam)).card = 2 := by
  rw [U3_eq_image hlam]
  unfold U3E
  rw [closingPairs3_card_imageL hlam E3, pairs3_E3_card]
lemma U6_pairs3_card {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) :
    (closingPairs3 (U6 lam)).card = 2 := by
  unfold U6
  rw [closingPairs3_card_imageL hlam E6, pairs3_E6_card]
lemma neg_one_not_mem_U3 {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (-1 : K) ∉ U3 lam := by
  intro h
  simp only [U3, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h
  · apply h2; linear_combination -h
  · rw [← h] at hlam; norm_num at hlam
  · have hlam0 : lam = 0 := by rw [← h] at hlam; linear_combination hlam
    rw [hlam0] at h; norm_num at h
end Lam
section Iota
variable [CharZero K]
lemma add_mul_i_ne_zero {i : K} (hi : i ^ 2 + 1 = 0) {x y : K} (hD : x ^ 2 + y ^ 2 ≠ 0) :
    x + y * i ≠ 0 := by
  intro h0
  have hcalc : (x + y * i) * (x - y * i) = x ^ 2 + y ^ 2 := by
    linear_combination -(y ^ 2) * hi
  rw [h0, zero_mul] at hcalc
  exact hD hcalc.symm
lemma U4_card {i : K} (hi : i ^ 2 + 1 = 0) : (U4 i).card = 4 := by
  have h0 : i ≠ 0 := by intro h; rw [h] at hi; norm_num at hi
  have h1 : i ≠ 1 := by intro h; rw [h] at hi; norm_num at hi
  have h2 : i ≠ -1 := by intro h; rw [h] at hi; norm_num at hi
  have h3 : i ≠ -i := by
    intro h
    have h2i : (2 : K) * i = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2i with h2z | hiz
    · norm_num at h2z
    · exact h0 hiz
  have h4 : (1 : K) ≠ -1 := by norm_num
  unfold U4
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · intro h
    simp only [Finset.mem_singleton] at h
    exact h3 h
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact h2 h.symm
    · exact h1 (by linear_combination h)
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact h4 h
    · exact h1 h.symm
    · exact h2 (by linear_combination h)
lemma U4_pairs3_card {i : K} (hi : i ^ 2 + 1 = 0) : (closingPairs3 (U4 i)).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rcases p with ⟨u1, u2⟩
  rw [mem_closingPairs3] at hp
  rcases hp with ⟨h1, h2, hc⟩
  simp only [U4, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> subst u1 <;> subst u2
  all_goals simp only [close3] at hc
  · norm_num at hc
  · norm_num at hc
  · have hc' : (1 : K) + (2 : K) * i = 0 := by linear_combination hc
    exact add_mul_i_ne_zero hi (x := (1 : K)) (y := (2 : K)) (by norm_num) hc'
  · have hc' : (1 : K) + (-2 : K) * i = 0 := by linear_combination hc
    exact add_mul_i_ne_zero hi (x := (1 : K)) (y := (-2 : K)) (by norm_num) hc'
  · norm_num at hc
  · norm_num at hc
  · norm_num at hc
  · norm_num at hc
  · have hc' : (2 : K) + (1 : K) * i = 0 := by linear_combination hc
    exact add_mul_i_ne_zero hi (x := (2 : K)) (y := (1 : K)) (by norm_num) hc'
  · have hc' : (0 : K) + (-1 : K) * i = 0 := by linear_combination hc
    exact add_mul_i_ne_zero hi (x := (0 : K)) (y := (-1 : K)) (by norm_num) hc'
  · have hc' : (0 : K) + (1 : K) * i = 0 := by linear_combination hc - (1 : K) * hi
    exact add_mul_i_ne_zero hi (x := (0 : K)) (y := (1 : K)) (by norm_num) hc'
  · have hc' : (2 : K) + (-1 : K) * i = 0 := by linear_combination hc - (-1 : K) * hi
    exact add_mul_i_ne_zero hi (x := (2 : K)) (y := (-1 : K)) (by norm_num) hc'
  · have hc' : (2 : K) + (-1 : K) * i = 0 := by linear_combination hc
    exact add_mul_i_ne_zero hi (x := (2 : K)) (y := (-1 : K)) (by norm_num) hc'
  · have hc' : (0 : K) + (1 : K) * i = 0 := by linear_combination hc
    exact add_mul_i_ne_zero hi (x := (0 : K)) (y := (1 : K)) (by norm_num) hc'
  · have hc' : (2 : K) + (1 : K) * i = 0 := by linear_combination hc - (-1 : K) * hi
    exact add_mul_i_ne_zero hi (x := (2 : K)) (y := (1 : K)) (by norm_num) hc'
  · have hc' : (0 : K) + (-1 : K) * i = 0 := by linear_combination hc - (1 : K) * hi
    exact add_mul_i_ne_zero hi (x := (0 : K)) (y := (-1 : K)) (by norm_num) hc'
end Iota
section Hazards
variable [CharZero K]
lemma U2_pairs3_card (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (closingPairs3 (U2 : Finset K)).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rcases p with ⟨u1, u2⟩
  rw [mem_closingPairs3] at hp
  rcases hp with ⟨h1, h2m, hc⟩
  simp only [U2, Finset.mem_insert, Finset.mem_singleton] at h1 h2m
  rcases h1 with h1 | h1 <;> rcases h2m with h2m | h2m <;> subst u1 <;> subst u2
  all_goals norm_num [close3] at hc
lemma neg_one_mem_U6 {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) : (-1 : K) ∈ U6 lam := by
  unfold U6
  exact Finset.mem_image.mpr ⟨(-1, 0), by decide, by simp [evalL]⟩
noncomputable def twoStepCoeff (U : Finset K) : ℚ := ((closingFirst2 U).card : ℚ) / (U.card : ℚ)
noncomputable def hazard2 (U : Finset K) (J : ℕ) : ℚ := twoStepCoeff U * (1 / (J : ℚ))
noncomputable def hazard3 (U : Finset K) (J : ℕ) : ℚ :=
  ((closingPairs3 U).card : ℚ) / ((U.card : ℚ) ^ 2) * (1 / (J : ℚ) ^ 2)
lemma U2_twoStepCoeff (h2 : (2 : K) ≠ 0) : twoStepCoeff (U2 : Finset K) = 1 / 2 := by
  unfold twoStepCoeff
  rw [closingFirst2_card_of_mem (U2 : Finset K) neg_one_mem_U2, U2_card h2]
  norm_num
lemma U4_twoStepCoeff {i : K} (hi : i ^ 2 + 1 = 0) : twoStepCoeff (U4 i) = 1 / 4 := by
  unfold twoStepCoeff
  rw [closingFirst2_card_of_mem (U4 i) (neg_one_mem_U4 i), U4_card hi]
  norm_num
lemma U6_twoStepCoeff {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) :
    twoStepCoeff (U6 lam) = 1 / 6 := by
  unfold twoStepCoeff
  rw [closingFirst2_card_of_mem (U6 lam) (neg_one_mem_U6 hlam), U6_card hlam]
  norm_num
lemma hazard2_formula (U : Finset K) (J : ℕ) (hJ : (J : ℚ) ≠ 0) (c : ℚ) (hc : twoStepCoeff U = c) :
    hazard2 U J = c / (J : ℚ) := by
  unfold hazard2
  rw [hc]
  field_simp [hJ]
lemma U2_hazard2 (h2 : (2 : K) ≠ 0) (J : ℕ) (hJ : (J : ℚ) ≠ 0) :
    hazard2 (U2 : Finset K) J = 1 / (2 * (J : ℚ)) := by
  rw [hazard2_formula _ J hJ _ (U2_twoStepCoeff h2)]
  field_simp [hJ]
lemma U4_hazard2 {i : K} (hi : i ^ 2 + 1 = 0) (J : ℕ) (hJ : (J : ℚ) ≠ 0) :
    hazard2 (U4 i) J = 1 / (4 * (J : ℚ)) := by
  rw [hazard2_formula _ J hJ _ (U4_twoStepCoeff hi)]
  field_simp [hJ]
lemma U6_hazard2 {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) (J : ℕ) (hJ : (J : ℚ) ≠ 0) :
    hazard2 (U6 lam) J = 1 / (6 * (J : ℚ)) := by
  rw [hazard2_formula _ J hJ _ (U6_twoStepCoeff hlam)]
  field_simp [hJ]
lemma U3_hazard3 {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) (J : ℕ) (hJ : (J : ℚ) ≠ 0) :
    hazard3 (U3 lam) J = 2 / (9 * (J : ℚ) ^ 2) := by
  unfold hazard3
  rw [U3_pairs3_card hlam, U3_card hlam]
  field_simp [hJ]
  ring
lemma U6_hazard3 {lam : K} (hlam : lam ^ 2 + lam + 1 = 0) (J : ℕ) (hJ : (J : ℚ) ≠ 0) :
    hazard3 (U6 lam) J = 2 / (36 * (J : ℚ) ^ 2) := by
  unfold hazard3
  rw [U6_pairs3_card hlam, U6_card hlam]
  field_simp [hJ]
  ring
end Hazards
end Units
end FoldCycles
