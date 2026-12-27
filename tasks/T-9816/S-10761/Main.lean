import Mathlib

namespace SemaevS3

variable {K : Type*} [Field K]

def S3 (a b : K) (x1 x2 x3 : K) : K :=
  (x1 - x2)^2 * x3^2 - 2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3
    + (x1 * x2 - a)^2 - 4 * b * (x1 + x2)

def S3tilde (a b : K) (e1 e2 x3 : K) : K :=
  (e1^2 - 4 * e2) * x3^2 - 2 * (e1 * (e2 + a) + 2 * b) * x3
    + (e2 - a)^2 - 4 * b * e1

theorem s3_symmetric (a b : K) (x1 x2 x3 : K) :
    S3 a b x1 x2 x3 = S3tilde a b (x1 + x2) (x1 * x2) x3 := by
  unfold S3 S3tilde
  ring

theorem s3_diagonal (a b : K) (x x3 : K) :
    S3tilde a b (2 * x) (x * x) x3 =
      -4 * (x^3 + a * x + b) * x3 + ((x^2 - a)^2 - 8 * b * x) := by
  unfold S3tilde
  ring

private lemma four_ne_zero (hx2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have h : (4 : K) = (2 : K) * (2 : K) := by ring
  rw [h]
  exact mul_ne_zero hx2 hx2

private lemma s3_linear_root (D C x3 : K) (hD : D ≠ 0) (h4 : (4 : K) ≠ 0) :
    (-4 * D * x3 + C = 0) ↔ x3 = C / (4 * D) := by
  constructor
  · intro h0
    have htmp : C - 4 * D * x3 = 0 := by
      calc
        C - 4 * D * x3 = -4 * D * x3 + C := by ring
        _ = 0 := h0
    have hC : C = 4 * D * x3 := sub_eq_zero.mp htmp
    rw [hC]
    field_simp [h4, hD]
  · intro hx
    have hC : C = 4 * D * x3 := by
      rw [hx]
      field_simp [h4, hD]
    rw [hC]
    ring

theorem s3_xonly (a b x x3 : K) (hx2 : (2 : K) ≠ 0) (hD : x^3 + a * x + b ≠ 0) :
    (S3tilde a b (2 * x) (x * x) x3 = 0) ↔
      x3 = ((x^2 - a)^2 - 8 * b * x) / (4 * (x^3 + a * x + b)) := by
  have hdiag := s3_diagonal a b x x3
  rw [hdiag]
  have h4 := four_ne_zero hx2
  exact s3_linear_root (x^3 + a * x + b) ((x^2 - a)^2 - 8 * b * x) x3 hD h4

end SemaevS3
