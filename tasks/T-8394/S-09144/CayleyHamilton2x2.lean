import Mathlib.Tactic

/-!
# Proposal companion: 2x2 Cayley-Hamilton, trace/determinant, and adjugate identities

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for 2x2 matrices over a
commutative ring `R`.
-/

namespace ECDLP.Cayley2x2

/-- Trace of a 2x2 matrix. -/
def trace2 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : R :=
  M 0 0 + M 1 1

/-- Determinant of a 2x2 matrix. -/
def det2 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : R :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- Adjugate of a 2x2 matrix. -/
def adj2 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

/-- **Cayley-Hamilton for 2x2 matrices:**
`M^2 - tr(M) M + det(M) I = 0`. -/
theorem cayley_hamilton {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    M * M - trace2 M • M + det2 M • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, trace2, det2, Fin.sum_univ_two] <;>
    ring

/-- Determinant multiplicativity for 2x2 matrices. -/
theorem det2_mul {R : Type*} [CommRing R]
    (M N : Matrix (Fin 2) (Fin 2) R) :
    det2 (M * N) = det2 M * det2 N := by
  simp [det2, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Trace additivity for 2x2 matrices. -/
theorem trace2_add {R : Type*} [CommRing R]
    (M N : Matrix (Fin 2) (Fin 2) R) :
    trace2 (M + N) = trace2 M + trace2 N := by
  simp [trace2]
  ring

/-- Adjugate identity: `M * adj(M) = det(M) I`. -/
theorem mul_adj2 {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    M * adj2 M = det2 M • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.smul_apply, adj2, det2,
      Fin.sum_univ_two] <;>
    ring

end ECDLP.Cayley2x2
