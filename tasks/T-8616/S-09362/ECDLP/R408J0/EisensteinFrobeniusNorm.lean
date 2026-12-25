import Mathlib.Tactic

namespace ECDLP.R408J0

/-- Eisenstein norm N(a + b*omega) = a^2 - a*b + b^2 over any CommRing R. -/
def eisenNorm {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 2 - a * b + b ^ 2

/-- Eisenstein trace T(a + b*omega) = 2*a - b over any CommRing R. -/
def eisenTrace {R : Type*} [CommRing R] (a b : R) : R :=
  2 * a - b

/-- Real part of Eisenstein product (a + b*omega) * (c + d*omega) using omega^2 = -1 - omega. -/
def eisenMulRe {R : Type*} [CommRing R] (a b c d : R) : R :=
  a * c - b * d

/-- Omega-coefficient of Eisenstein product (a + b*omega) * (c + d*omega). -/
def eisenMulIm {R : Type*} [CommRing R] (a b c d : R) : R :=
  a * d + b * c - b * d

/-- Norm multiplicativity in Z[omega] (and over any CommRing R):
N((a + b*omega)*(c + d*omega)) = N(a + b*omega) * N(c + d*omega). -/
theorem eisenNorm_mul {R : Type*} [CommRing R] (a b c d : R) :
    eisenNorm (eisenMulRe a b c d) (eisenMulIm a b c d) =
      eisenNorm a b * eisenNorm c d := by
  unfold eisenNorm eisenMulRe eisenMulIm
  ring

/-- Characteristic polynomial of pi = a + b*omega when omega^2 + omega + 1 = 0:
pi^2 - (2*a - b)*pi + N(a, b) = 0. -/
theorem frobenius_charpoly {R : Type*} [CommRing R] (a b ω : R)
    (hω : ω ^ 2 + ω + 1 = 0) :
    (a + b * ω) ^ 2 - eisenTrace a b * (a + b * ω) + eisenNorm a b = 0 := by
  unfold eisenTrace eisenNorm
  linear_combination b ^ 2 * hω

/-- Group-order norm identity: N(a - 1, b) = N(a, b) + 1 - (2*a - b). -/
theorem eisenNorm_sub_one {R : Type*} [CommRing R] (a b : R) :
    eisenNorm (a - 1) b = eisenNorm a b + 1 - eisenTrace a b := by
  unfold eisenNorm eisenTrace
  ring

/-- Cornacchia bridge: 4 * N(a, b) = (2*a - b)^2 + 3 * b^2. -/
theorem four_mul_eisenNorm {R : Type*} [CommRing R] (a b : R) :
    4 * eisenNorm a b = (eisenTrace a b) ^ 2 + 3 * b ^ 2 := by
  unfold eisenNorm eisenTrace
  ring

/-- Conjugate factorization in R[omega]: (a + b*omega) * ((a - b) - b*omega) = N(a, b)
and (a + b*omega) + ((a - b) - b*omega) = T(a, b). -/
theorem eisen_conj_mul_add {R : Type*} [CommRing R] (a b ω : R)
    (hω : ω ^ 2 + ω + 1 = 0) :
    (a + b * ω) * ((a - b) - b * ω) = eisenNorm a b ∧
    (a + b * ω) + ((a - b) - b * ω) = eisenTrace a b := by
  unfold eisenNorm eisenTrace
  constructor
  · linear_combination -b ^ 2 * hω
  · ring

/-- All 6 Eisenstein units {1, -1, omega, -omega, omega^2 = -1-omega, -omega^2 = 1+omega}
have norm 1, so multiplying (a, b) by any unit preserves N(a, b). -/
theorem eisenUnits_norm_one {R : Type*} [CommRing R] (a b : R) :
    eisenNorm (1 : R) 0 = 1 ∧
    eisenNorm (-1 : R) 0 = 1 ∧
    eisenNorm (0 : R) 1 = 1 ∧
    eisenNorm (0 : R) (-1) = 1 ∧
    eisenNorm (-1 : R) (-1) = 1 ∧
    eisenNorm (1 : R) 1 = 1 ∧
    eisenNorm (-b) (a - b) = eisenNorm a b ∧
    eisenNorm (b - a) (-a) = eisenNorm a b := by
  unfold eisenNorm
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Target theorem ECDLP.R408J0.H1: Over any CommRing R with omega^2 + omega + 1 = 0:
(1) N(a, b) = a^2 - a*b + b^2 is multiplicative under Eisenstein multiplication;
(2) pi = a + b*omega satisfies pi^2 - (2*a - b)*pi + N(a, b) = 0;
(3) N(a - 1, b) = N(a, b) + 1 - (2*a - b). -/
theorem H1 {R : Type*} [CommRing R] (a b c d ω : R)
    (hω : ω ^ 2 + ω + 1 = 0) :
    eisenNorm (a * c - b * d) (a * d + b * c - b * d) =
      eisenNorm a b * eisenNorm c d ∧
    (a + b * ω) ^ 2 - (2 * a - b) * (a + b * ω) + eisenNorm a b = 0 ∧
    eisenNorm (a - 1) b = eisenNorm a b + 1 - (2 * a - b) := by
  refine ⟨eisenNorm_mul a b c d, frobenius_charpoly a b ω hω, eisenNorm_sub_one a b⟩

end ECDLP.R408J0
