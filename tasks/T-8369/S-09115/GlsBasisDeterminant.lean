import Mathlib.Tactic

/-!
# T-8369 companion: closed-form 4x4 Minkowski-short BLS12 G_2 GLS kernel basis

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R403J0`
proving `ECDLP.R403J0.H3`: the closed-form 4x4 GLS basis `B` with rows
`(-z,1,0,0)`, `(0,-z,1,0)`, `(0,0,-z,1)`, `(-1,0,1,-z)` has exact determinant
`det(B) = r(z) = z^4 - z^2 + 1`, and every row lies in the kernel
`{v : sum v_i z^i ≡ 0 mod r(z)}`.
-/

namespace ECDLP.R403J0

/-- BLS12 subgroup-order polynomial `r(z) = z^4 - z^2 + 1`. -/
def bls12R (z : ℤ) : ℤ := z ^ 4 - z ^ 2 + 1

/-- Closed-form 4x4 Minkowski-short BLS12 GLS kernel basis matrix. -/
def glsBasis (z : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ -z, 1, 0, 0;
      0, -z, 1, 0;
      0, 0, -z, 1;
      -1, 0, 1, -z]

/-- Dot product of a row vector `(v0,v1,v2,v3)` with `(1,z,z^2,z^3)`. -/
def kernelForm (z : ℤ) (v : Fin 4 → ℤ) : ℤ :=
  v 0 + v 1 * z + v 2 * z ^ 2 + v 3 * z ^ 3

/-- **T-8369 target theorem `ECDLP.R403J0.H3`**: exact determinant and kernel
membership of every row of the closed-form 4x4 BLS12 GLS basis. -/
theorem H3 (z : ℤ) :
    (glsBasis z).det = bls12R z ∧
    (bls12R z ∣ kernelForm z (glsBasis z 0)) ∧
    (bls12R z ∣ kernelForm z (glsBasis z 1)) ∧
    (bls12R z ∣ kernelForm z (glsBasis z 2)) ∧
    (bls12R z ∣ kernelForm z (glsBasis z 3)) := by
  have hdet : (glsBasis z).det = bls12R z := by
    dsimp only [bls12R]
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, glsBasis, Fin.succAbove]
    ring
  have h0 : kernelForm z (glsBasis z 0) = 0 := by
    simp [kernelForm, glsBasis]
  have h1 : kernelForm z (glsBasis z 1) = 0 := by
    simp [kernelForm, glsBasis]
    ring
  have h2 : kernelForm z (glsBasis z 2) = 0 := by
    simp [kernelForm, glsBasis]
    ring
  have h3 : kernelForm z (glsBasis z 3) = -bls12R z := by
    simp [kernelForm, glsBasis, bls12R]
    ring
  refine ⟨hdet, ?_, ?_, ?_, ?_⟩
  · rw [h0]; exact dvd_zero _
  · rw [h1]; exact dvd_zero _
  · rw [h2]; exact dvd_zero _
  · rw [h3]; exact ⟨-1, by ring⟩

end ECDLP.R403J0
