import Mathlib

/-- Single Crandall fold: `h * M + l` agrees with `h * c + l` modulo `M - c`. -/
theorem crandall_single_fold {R : Type*} [CommRing R] (M c h l : R) :
    M - c ∣ (h * M + l) - (h * c + l) := by
  refine ⟨h, ?_⟩
  ring

/-- Double Crandall fold: folding the high part of `h * c + l` again stays congruent. -/
theorem crandall_double_fold {R : Type*} [CommRing R] (M c h l h2 l2 : R)
    (hsplit : h * c + l = h2 * M + l2) :
    M - c ∣ (h * M + l) - (h2 * c + l2) := by
  have h1 : M - c ∣ (h * M + l) - (h * c + l) := crandall_single_fold M c h l
  have h2dvd : M - c ∣ (h2 * M + l2) - (h2 * c + l2) := crandall_single_fold M c h2 l2
  have hsum : (h * M + l) - (h2 * c + l2) =
      ((h * M + l) - (h * c + l)) + ((h2 * M + l2) - (h2 * c + l2)) := by
    rw [hsplit]
    ring
  rw [hsum]
  exact dvd_add h1 h2dvd

/-- Negation preserves the Crandall congruence. -/
theorem crandall_negation {R : Type*} [CommRing R] (M c h l : R) :
    M - c ∣ (-(h * M + l)) - (-(h * c + l)) := by
  obtain ⟨k, hk⟩ := crandall_single_fold M c h l
  refine ⟨-k, ?_⟩
  calc
    (-(h * M + l)) - (-(h * c + l)) = -((h * M + l) - (h * c + l)) := by ring
    _ = -((M - c) * k) := by rw [hk]
    _ = (M - c) * (-k) := by ring

/-- Powers agree: `M ^ k` is congruent to `c ^ k` modulo `M - c`. -/
theorem crandall_pow {R : Type*} [CommRing R] (M c : R) (k : ℕ) :
    M - c ∣ M ^ k - c ^ k := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    ring
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨M * t + c ^ k, ?_⟩
    calc
      M ^ (k + 1) - c ^ (k + 1) = M * (M ^ k - c ^ k) + c ^ k * (M - c) := by ring
      _ = M * ((M - c) * t) + c ^ k * (M - c) := by rw [ht]
      _ = (M - c) * (M * t + c ^ k) := by ring

/-- Carry bound for one fold when both limbs are below `M`. -/
theorem crandall_carry_bound (M c h l : ℤ)
    (_hM : 0 < M) (hc : 0 ≤ c) (_hh0 : 0 ≤ h) (hh : h < M) (_hl0 : 0 ≤ l) (hl : l < M) :
    h * c + l < (c + 1) * M := by
  have hh' : h ≤ M - 1 := by linarith
  have hl' : l ≤ M - 1 := by linarith
  have hmul : h * c ≤ (M - 1) * c := mul_le_mul_of_nonneg_right hh' hc
  have hsum : h * c + l ≤ (M - 1) * c + (M - 1) := add_le_add hmul hl'
  have hbound : (M - 1) * c + (M - 1) = (c + 1) * (M - 1) := by ring
  have hlt : (c + 1) * (M - 1) < (c + 1) * M := by
    have hc1 : 0 < c + 1 := by linarith
    nlinarith
  linarith

/-- One conditional subtraction reduces a value in `[0, 2 * (M - c))` into `[0, M - c)`. -/
theorem crandall_conditional_subtraction (M c x : ℤ)
    (_hp : 0 < M - c) (hx0 : 0 ≤ x) (hx : x < 2 * (M - c)) :
    0 ≤ (if x < M - c then x else x - (M - c)) ∧
      (if x < M - c then x else x - (M - c)) < M - c ∧
      (M - c) ∣ x - (if x < M - c then x else x - (M - c)) := by
  by_cases hlt : x < M - c
  · rw [ite_eq_left hlt]
    refine ⟨hx0, hlt, ?_⟩
    rw [sub_self]
    exact dvd_zero (M - c)
  · rw [ite_eq_right hlt]
    have hge : M - c ≤ x := le_of_not_gt hlt
    refine ⟨?_, ?_, ?_⟩
    · linarith
    · linarith
    · refine ⟨1, ?_⟩
      ring
