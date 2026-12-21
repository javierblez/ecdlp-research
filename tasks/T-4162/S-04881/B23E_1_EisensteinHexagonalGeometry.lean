import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B23E_1

def eNorm {R : Type*} [CommRing R] (a b : R) : R := a ^ 2 - a * b + b ^ 2
def eInner {R : Type*} [CommRing R] (a b c d : R) : R := 2 * a * c - a * d - b * c + 2 * b * d

/-- Eisenstein Hexagonal-Lattice Bilinear Form, Lagrange-Eisenstein Identity, and `120°` Rotation
    Theorem over ANY `CommRing R`. -/
theorem eisenstein_bilinear_and_rotation {R : Type*} [CommRing R] (a b c d : R) :
    (eInner a b a b = 2 * eNorm a b) ∧
    (eNorm (a + c) (b + d) = eNorm a b + eInner a b c d + eNorm c d) ∧
    (4 * eNorm a b * eNorm c d = eInner a b c d ^ 2 + 3 * (a * d - b * c) ^ 2) ∧
    (eNorm (-b) (a - b) = eNorm a b ∧ eInner a b (-b) (a - b) = -eNorm a b) := by
  unfold eNorm eInner
  exact ⟨by ring, by ring, by ring, ⟨by ring, by ring⟩⟩

/-- Sharp Eisenstein Cauchy-Schwarz & Hexagonal Packing Inequalities over `ℤ`:
    `eInner(x, y)^2 ≤ 4 * eNorm(x) * eNorm(y)` AND `3 * det(x, y)^2 ≤ 4 * eNorm(x) * eNorm(y)`. -/
theorem eisenstein_cauchy_schwarz_and_det_bound (a b c d : ℤ) :
    (eInner a b c d ^ 2 ≤ 4 * eNorm a b * eNorm c d) ∧
    (3 * (a * d - b * c) ^ 2 ≤ 4 * eNorm a b * eNorm c d) := by
  have hid := (eisenstein_bilinear_and_rotation a b c d).2.2.1
  have hsq1 : 0 ≤ eInner a b c d ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (a * d - b * c) ^ 2 := sq_nonneg _
  constructor <;> linarith

end B23E_1
