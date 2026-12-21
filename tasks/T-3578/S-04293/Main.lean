import Mathlib

variable {R : Type*} [CommRing R]

def psi (w : R) (p : R × R) : R × R := (w * p.1, -p.2)

def phi (w : R) (p : R × R) : R × R := (w * p.1, p.2)

def neg (p : R × R) : R × R := (p.1, -p.2)

lemma cube_eq_one {w : R} (hw : w ^ 2 + w + 1 = 0) : w ^ 3 = 1 := by
  have h : w ^ 3 - 1 = (w - 1) * (w ^ 2 + w + 1) := by ring
  rw [hw, mul_zero] at h
  exact sub_eq_zero.mp h

theorem psi_preserves_curve {w : R} (hw : w ^ 2 + w + 1 = 0) (b x y : R)
    (h : y ^ 2 = x ^ 3 + b) :
    (-y) ^ 2 = (w * x) ^ 3 + b := by
  rw [neg_sq, h, mul_pow, cube_eq_one hw, one_mul]

theorem psi_iterate_two (w : R) (p : R × R) :
    (psi w)^[2] p = (w ^ 2 * p.1, p.2) := by
  simp [psi, pow_two, mul_assoc]

theorem psi_iterate_two_eq_phi_sq (w : R) (p : R × R) :
    (psi w)^[2] p = (phi w)^[2] p := by
  rw [psi_iterate_two]
  simp [phi, pow_two, mul_assoc]

theorem psi_iterate_three {w : R} (hw : w ^ 2 + w + 1 = 0) (p : R × R) :
    (psi w)^[3] p = (p.1, -p.2) := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, Function.iterate_succ_apply', psi_iterate_two]
  simp only [psi]
  rw [← mul_assoc, show w * w ^ 2 = w ^ 3 by ring, cube_eq_one hw, one_mul]

theorem psi_iterate_three_eq_neg {w : R} (hw : w ^ 2 + w + 1 = 0) (p : R × R) :
    (psi w)^[3] p = neg p := by
  rw [psi_iterate_three hw]
  rfl

theorem psi_iterate_six {w : R} (hw : w ^ 2 + w + 1 = 0) (p : R × R) :
    (psi w)^[6] p = p := by
  have h3 : (psi w)^[3] p = neg p := psi_iterate_three_eq_neg hw p
  calc
    (psi w)^[6] p = (psi w)^[3] ((psi w)^[3] p) := by
      rw [show (6 : ℕ) = 3 + 3 by norm_num, Function.iterate_add_apply]
    _ = (psi w)^[3] (neg p) := by rw [h3]
    _ = neg (neg p) := psi_iterate_three_eq_neg hw (neg p)
    _ = p := by simp [neg]

theorem psi_six_eq_id {w : R} (hw : w ^ 2 + w + 1 = 0) :
    (psi w)^[6] = id := by
  funext p
  exact psi_iterate_six hw p

theorem psi_orbit_invariants {w : R} (hw : w ^ 2 + w + 1 = 0) (p : R × R) (n : ℕ) :
    (((psi w)^[n] p).1) ^ 3 = p.1 ^ 3 ∧
      (((psi w)^[n] p).2) ^ 2 = p.2 ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      constructor
      · change (w * ((psi w)^[n] p).1) ^ 3 = p.1 ^ 3
        rw [mul_pow, cube_eq_one hw, one_mul, ih.1]
      · change (-((psi w)^[n] p).2) ^ 2 = p.2 ^ 2
        rw [neg_sq, ih.2]
