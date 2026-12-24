import Mathlib.Tactic

/-!
# Proposal companion: quaternion algebra and norm multiplicativity

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for Hamilton quaternions
over a commutative ring `R`, proving norm multiplicativity
`N(p*q) = N(p) * N(q)` and the conjugation identity `q * conj(q) = N(q)`.
-/

namespace ECDLP.QuaternionAlgebra

/-- Hamilton product of quaternions represented by `(a,b,c,d)`. -/
def qmul {R : Type*} [CommRing R]
    (p q : R × R × R × R) : R × R × R × R :=
  (p.1 * q.1 - p.2.1 * q.2.1 - p.2.2.1 * q.2.2.1 - p.2.2.2 * q.2.2.2,
   p.1 * q.2.1 + p.2.1 * q.1 + p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1,
   p.1 * q.2.2.1 - p.2.1 * q.2.2.2 + p.2.2.1 * q.1 + p.2.2.2 * q.2.1,
   p.1 * q.2.2.2 + p.2.1 * q.2.2.1 - p.2.2.1 * q.2.1 + p.2.2.2 * q.1)

/-- Quaternion norm `N(a,b,c,d) = a^2 + b^2 + c^2 + d^2`. -/
def qnorm {R : Type*} [CommRing R] (p : R × R × R × R) : R :=
  p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2

/-- Quaternion conjugate `(a,b,c,d) -> (a,-b,-c,-d)`. -/
def qconj {R : Type*} [CommRing R] (p : R × R × R × R) : R × R × R × R :=
  (p.1, -p.2.1, -p.2.2.1, -p.2.2.2)

/-- **Norm multiplicativity:** `N(p*q) = N(p)*N(q)`. -/
theorem qnorm_mul {R : Type*} [CommRing R]
    (p q : R × R × R × R) :
    qnorm (qmul p q) = qnorm p * qnorm q := by
  dsimp only [qnorm, qmul]
  ring

/-- Conjugation identity: `q * conj(q) = (N(q),0,0,0)`. -/
theorem qmul_qconj {R : Type*} [CommRing R] (q : R × R × R × R) :
    qmul q (qconj q) = (qnorm q, 0, 0, 0) := by
  apply Prod.ext
  · dsimp only [qmul, qconj, qnorm]
    ring
  apply Prod.ext
  · dsimp only [qmul, qconj]
    ring
  apply Prod.ext
  · dsimp only [qmul, qconj]
    ring
  · dsimp only [qmul, qconj]
    ring

/-- Imaginary units multiply as `i*j = k` and `j*i = -k`. -/
theorem qmul_ij : qmul ((0 : ℤ), 1, 0, 0) (0, 0, 1, 0) = (0, 0, 0, 1) := by
  simp [qmul]

/-- Anticommutation witness `j*i = -k`. -/
theorem qmul_ji : qmul ((0 : ℤ), 0, 1, 0) (0, 1, 0, 0) = (0, 0, 0, -1) := by
  simp [qmul]

end ECDLP.QuaternionAlgebra
