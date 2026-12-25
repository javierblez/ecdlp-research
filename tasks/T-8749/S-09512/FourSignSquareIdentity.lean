import Mathlib.Tactic

namespace FourSignSquareIdentity

def fourSignSqSum {R : Type*} [CommRing R] (a b c : R) : R :=
  (a + b + c) ^ 2 + (a + b - c) ^ 2 + (a - b + c) ^ 2 + (-a + b + c) ^ 2

theorem four_sign_square_identity {R : Type*} [CommRing R] (a b c : R) :
    (a + b + c) ^ 2 + (a + b - c) ^ 2 + (a - b + c) ^ 2 + (-a + b + c) ^ 2 =
      4 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  ring

theorem four_sign_hadamard4 {R : Type*} [CommRing R] (a b c d : R) :
    (a + b + c + d) ^ 2 + (a + b - c - d) ^ 2 +
      (a - b + c - d) ^ 2 + (a - b - c + d) ^ 2 =
      4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  ring

theorem four_sign_square_perm_ab {R : Type*} [CommRing R] (a b c : R) :
    fourSignSqSum b a c = fourSignSqSum a b c := by
  unfold fourSignSqSum
  ring

theorem four_sign_square_perm_bc {R : Type*} [CommRing R] (a b c : R) :
    fourSignSqSum a c b = fourSignSqSum a b c := by
  unfold fourSignSqSum
  ring

theorem four_sign_square_neg_a {R : Type*} [CommRing R] (a b c : R) :
    fourSignSqSum (-a) b c = fourSignSqSum a b c := by
  unfold fourSignSqSum
  ring

theorem four_sign_square_scale {R : Type*} [CommRing R] (k a b c : R) :
    fourSignSqSum (k * a) (k * b) (k * c) = k ^ 2 * fourSignSqSum a b c := by
  unfold fourSignSqSum
  ring

theorem four_sign_square_zero_c {R : Type*} [CommRing R] (a b : R) :
    fourSignSqSum a b 0 = 2 * ((a + b) ^ 2 + (a - b) ^ 2) := by
  unfold fourSignSqSum
  ring

theorem four_sign_square_int_nonneg (a b c : ℤ) :
    0 ≤ fourSignSqSum a b c := by
  unfold fourSignSqSum
  rw [four_sign_square_identity]
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]

theorem four_sign_square_int_eq_zero_iff (a b c : ℤ) :
    fourSignSqSum a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  unfold fourSignSqSum
  rw [four_sign_square_identity]
  constructor
  · intro h
    have hsum : a ^ 2 + b ^ 2 + c ^ 2 = 0 := by linarith
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    exact ⟨ha, hb, hc⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ring

end FourSignSquareIdentity
