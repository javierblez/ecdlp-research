import Mathlib

namespace ECDLP.R351J0

/-- `ECDLP.R351J0.H1`: cleared-denominator Velu 3-isogeny curve identity for
`E_b : y^2 = x^3 + b` mapping to `E_{-27b}`. -/
theorem H1 {R : Type*} [CommRing R] (b x y : R) (h : y ^ 2 = x ^ 3 + b) :
    (y * (x ^ 3 - 8 * b)) ^ 2 * x ^ 3 =
      (x * (x ^ 3 + 4 * b)) ^ 3 - 27 * b * (x ^ 3) ^ 3 := by
  have hy : y ^ 2 = x ^ 3 + b := h
  calc
    (y * (x ^ 3 - 8 * b)) ^ 2 * x ^ 3
        = y ^ 2 * (x ^ 3 - 8 * b) ^ 2 * x ^ 3 := by ring
    _ = (x ^ 3 + b) * (x ^ 3 - 8 * b) ^ 2 * x ^ 3 := by rw [hy]
    _ = (x * (x ^ 3 + 4 * b)) ^ 3 - 27 * b * (x ^ 3) ^ 3 := by ring

/-- `ECDLP.R351J0.H2`: the mod-`p` isomorphism `iota(x,y)=(s^2 x, s^3 y)`
maps `E_b` into `E_{-27b}` when `s^2 + 3 = q p`. -/
theorem H2 (p q s x y b : Int)
    (hs : s ^ 2 + 3 = q * p) (hy : y ^ 2 = x ^ 3 + b) :
    p ∣ (s ^ 3 * y) ^ 2 - ((s ^ 2 * x) ^ 3 - 27 * b) := by
  have hp : p ∣ s ^ 2 + 3 := ⟨q, by rw [hs, mul_comm]⟩
  have hs6 : p ∣ s ^ 6 + 27 := by
    have hfac : s ^ 6 + 27 = (s ^ 2 + 3) * (s ^ 4 - 3 * s ^ 2 + 9) := by
      ring
    rw [hfac]
    exact dvd_mul_of_dvd_left hp (s ^ 4 - 3 * s ^ 2 + 9)
  have hb : p ∣ b * (s ^ 6 + 27) := by
    rw [mul_comm]
    exact dvd_mul_of_dvd_left hs6 b
  have heq :
      (s ^ 3 * y) ^ 2 - ((s ^ 2 * x) ^ 3 - 27 * b) = b * (s ^ 6 + 27) := by
    calc
      (s ^ 3 * y) ^ 2 - ((s ^ 2 * x) ^ 3 - 27 * b)
          = s ^ 6 * y ^ 2 - s ^ 6 * x ^ 3 + 27 * b := by ring
      _ = s ^ 6 * (x ^ 3 + b) - s ^ 6 * x ^ 3 + 27 * b := by rw [hy]
      _ = b * (s ^ 6 + 27) := by ring
  rw [heq]
  exact hb

/-- Ring form of the isomorphism `E_b -> E_{-27b}`, `(x,y) |-> (s^2 x, s^3 y)`,
when `s^2 = -3`. -/
theorem iso_curve {R : Type*} [CommRing R] (s x y b : R)
    (hs : s ^ 2 = -3) (hy : y ^ 2 = x ^ 3 + b) :
    (s ^ 3 * y) ^ 2 = (s ^ 2 * x) ^ 3 - 27 * b := by
  have hs6 : s ^ 6 = -27 := by
    calc
      s ^ 6 = (s ^ 2) ^ 3 := by ring
      _ = (-3) ^ 3 := by rw [hs]
      _ = -27 := by norm_num
  calc
    (s ^ 3 * y) ^ 2 = s ^ 6 * y ^ 2 := by ring
    _ = (-27) * (x ^ 3 + b) := by rw [hy, hs6]
    _ = (s ^ 2 * x) ^ 3 - 27 * b := by rw [hs]; ring

/-- Eisenstein norm identity `(2a-b)^2 + 3b^2 = 4(a^2-ab+b^2)`. -/
theorem eisenstein_norm {R : Type*} [CommRing R] (a b : R) :
    (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 * (a ^ 2 - a * b + b ^ 2) := by
  ring

/-- Quadratic Eisenstein norm identity `(2*lam+1)^2 + 3 = 4 q r` from
`lam^2 + lam + 1 = q r`. -/
theorem eisenstein_qr {R : Type*} [CommRing R] (lam q r : R)
    (h : lam ^ 2 + lam + 1 = q * r) :
    (2 * lam + 1) ^ 2 + 3 = 4 * q * r := by
  calc
    (2 * lam + 1) ^ 2 + 3 = 4 * (lam ^ 2 + lam + 1) := by ring
    _ = 4 * (q * r) := by rw [h]
    _ = 4 * q * r := by ring

/-- Fraction-free x-coordinate identity for the dual composition
`dual(phi(P)) = [3]P`.  After clearing the nonzero denominators `9 x^2` of
the rational maps, the numerator of the dual x-coordinate times the square
of the `[3]P` denominator equals the numerator of the `[3]P` x-coordinate
times the square of the dual denominator. -/
theorem dual_x_cleared {R : Type*} [CommRing R] (b x y : R)
    (hy : y ^ 2 = x ^ 3 + b) :
    (x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3) *
        (3 * x ^ 3 - 4 * y ^ 2) ^ 2 =
      (81 * x ^ 9 - 144 * x ^ 3 * y ^ 4 + 64 * y ^ 6) *
        (x ^ 3 + 4 * b) ^ 2 := by
  have hy2 : y ^ 2 = x ^ 3 + b := hy
  have hy4 : y ^ 4 = (x ^ 3 + b) ^ 2 := by
    linear_combination (y ^ 2 + x ^ 3 + b) * hy
  have hy6 : y ^ 6 = (x ^ 3 + b) ^ 3 := by
    linear_combination (y ^ 4 + y ^ 2 * (x ^ 3 + b) + (x ^ 3 + b) ^ 2) * hy
  rw [hy2, hy4, hy6]
  ring

/-- `ECDLP.R351J0.H3`: Eisenstein norm-3 endomorphism algebra package:
the two norm identities, the `E_b -> E_{-27b}` isomorphism identity, and the
fraction-free dual-composition x-coordinate identity. -/
theorem H3 {R : Type*} [CommRing R] (a b x y s lam q r : R)
    (hy : y ^ 2 = x ^ 3 + b) (hs : s ^ 2 = -3)
    (hlam : lam ^ 2 + lam + 1 = q * r) :
    ((2 * a - b) ^ 2 + 3 * b ^ 2 = 4 * (a ^ 2 - a * b + b ^ 2)) ∧
      ((2 * lam + 1) ^ 2 + 3 = 4 * q * r) ∧
      ((s ^ 3 * y) ^ 2 = (s ^ 2 * x) ^ 3 - 27 * b) ∧
      ((x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3) *
          (3 * x ^ 3 - 4 * y ^ 2) ^ 2 =
        (81 * x ^ 9 - 144 * x ^ 3 * y ^ 4 + 64 * y ^ 6) *
          (x ^ 3 + 4 * b) ^ 2) := by
  exact ⟨eisenstein_norm a b, eisenstein_qr lam q r hlam,
    iso_curve s x y b hs hy, dual_x_cleared b x y hy⟩

/-- `ECDLP.R351J0.main`: full synthesis of the Velu 3-isogeny identity,
Eisenstein norm identities, `E_b -> E_{-27b}` isomorphism, and the
fraction-free dual x-coordinate identity. -/
theorem main {R : Type*} [CommRing R] (a b x y s lam q r : R)
    (hy : y ^ 2 = x ^ 3 + b) (hs : s ^ 2 = -3)
    (hlam : lam ^ 2 + lam + 1 = q * r) :
    ((y * (x ^ 3 - 8 * b)) ^ 2 * x ^ 3 =
        (x * (x ^ 3 + 4 * b)) ^ 3 - 27 * b * (x ^ 3) ^ 3) ∧
      ((2 * a - b) ^ 2 + 3 * b ^ 2 = 4 * (a ^ 2 - a * b + b ^ 2)) ∧
      ((2 * lam + 1) ^ 2 + 3 = 4 * q * r) ∧
      ((s ^ 3 * y) ^ 2 = (s ^ 2 * x) ^ 3 - 27 * b) ∧
      ((x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3) *
          (3 * x ^ 3 - 4 * y ^ 2) ^ 2 =
        (81 * x ^ 9 - 144 * x ^ 3 * y ^ 4 + 64 * y ^ 6) *
          (x ^ 3 + 4 * b) ^ 2) := by
  exact ⟨H1 b x y hy, eisenstein_norm a b, eisenstein_qr lam q r hlam,
    iso_curve s x y b hs hy, dual_x_cleared b x y hy⟩

end ECDLP.R351J0
