import Mathlib.Tactic.Ring

namespace ECDLP
namespace EulerFourSquare

/-- Exact Euler four-square identity over any commutative ring `R`. -/
theorem euler_four_square {R : Type*} [CommRing R] (a b c d e f g h : R) :
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2) =
      (a * e - b * f - c * g - d * h) ^ 2 +
      (a * f + b * e + c * h - d * g) ^ 2 +
      (a * g - b * h + c * e + d * f) ^ 2 +
      (a * h + b * g - c * f + d * e) ^ 2 := by
  ring

/-- Conjugate variant of Euler four-square identity corresponding to `N(p * conj q)`. -/
theorem euler_four_square_conj {R : Type*} [CommRing R] (a b c d e f g h : R) :
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2) =
      (a * e + b * f + c * g + d * h) ^ 2 +
      (a * f - b * e - c * h + d * g) ^ 2 +
      (a * g + b * h - c * e - d * f) ^ 2 +
      (a * h - b * g + c * f - d * e) ^ 2 := by
  ring

/-- Brahmagupta-Fibonacci two-square specialization (`c = d = g = h = 0`). -/
theorem brahmagupta_fibonacci_specialization {R : Type*} [CommRing R] (a b e f : R) :
    (a ^ 2 + b ^ 2) * (e ^ 2 + f ^ 2) =
      (a * e - b * f) ^ 2 + (a * f + b * e) ^ 2 := by
  have h := euler_four_square a b (0 : R) 0 e f 0 0
  simpa using h

/-- Quaternion over an arbitrary commutative ring `R`. -/
structure Quat (R : Type*) where
  re : R
  imI : R
  imJ : R
  imK : R

/-- Hamilton quaternion product over a commutative ring `R`. -/
def qmul {R : Type*} [CommRing R] (p q : Quat R) : Quat R :=
  { re := p.re * q.re - p.imI * q.imI - p.imJ * q.imJ - p.imK * q.imK
    imI := p.re * q.imI + p.imI * q.re + p.imJ * q.imK - p.imK * q.imJ
    imJ := p.re * q.imJ - p.imI * q.imK + p.imJ * q.re + p.imK * q.imI
    imK := p.re * q.imK + p.imI * q.imJ - p.imJ * q.imI + p.imK * q.re }

/-- Quaternion conjugation over a commutative ring `R`. -/
def qconj {R : Type*} [CommRing R] (q : Quat R) : Quat R :=
  { re := q.re, imI := -q.imI, imJ := -q.imJ, imK := -q.imK }

/-- Reduced norm `N(q) = a^2 + b^2 + c^2 + d^2`. -/
def qnorm {R : Type*} [CommRing R] (q : Quat R) : R :=
  q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2

/-- Scalar embedding `r |-> (r, 0, 0, 0)`. -/
def qscalar {R : Type*} [CommRing R] (r : R) : Quat R :=
  { re := r, imI := 0, imJ := 0, imK := 0 }

/-- Quaternion norm multiplicativity: `N(p * q) = N(p) * N(q)`. -/
theorem qnorm_mul {R : Type*} [CommRing R] (p q : Quat R) :
    qnorm (qmul p q) = qnorm p * qnorm q := by
  unfold qnorm qmul
  ring

/-- Conjugation preserves the reduced norm. -/
theorem qnorm_conj {R : Type*} [CommRing R] (q : Quat R) :
    qnorm (qconj q) = qnorm q := by
  unfold qnorm qconj
  ring

/-- `q * conj(q) = (N(q), 0, 0, 0)`. -/
theorem qmul_conj_self {R : Type*} [CommRing R] (q : Quat R) :
    qmul q (qconj q) = qscalar (qnorm q) := by
  unfold qmul qconj qscalar qnorm
  congr 1 <;> ring

/-- `conj(q) * q = (N(q), 0, 0, 0)`. -/
theorem qconj_mul_self {R : Type*} [CommRing R] (q : Quat R) :
    qmul (qconj q) q = qscalar (qnorm q) := by
  unfold qmul qconj qscalar qnorm
  congr 1 <;> ring

/-- Conjugation is an anti-homomorphism: `conj(p * q) = conj(q) * conj(p)`. -/
theorem qconj_mul {R : Type*} [CommRing R] (p q : Quat R) :
    qconj (qmul p q) = qmul (qconj q) (qconj p) := by
  unfold qconj qmul
  congr 1 <;> ring

/-- Hamilton quaternion multiplication is associative over any commutative ring. -/
theorem qmul_assoc {R : Type*} [CommRing R] (p q r : Quat R) :
    qmul (qmul p q) r = qmul p (qmul q r) := by
  unfold qmul
  congr 1 <;> ring

end EulerFourSquare
end ECDLP
