import Mathlib.Tactic.Ring

namespace B01D_2

def onJ0Jac {R : Type*} [CommRing R] (b X Y Z : R) : Prop :=
  Y ^ 2 = X ^ 3 + b * Z ^ 6

/-- Explicit degree-3 Vélu isogeny `ψ_b : E_b → E_{-27b}` in Jacobian coordinates:
    `(x, y) ↦ (X1, Y1, Z1) = (x^3 + 4b, y*(x^3 - 8b), x)`. -/
theorem j0_velu_3iso_on_curve {R : Type*} [CommRing R] (b x y : R)
    (h : y ^ 2 = x ^ 3 + b) :
    onJ0Jac (-27 * b) (x ^ 3 + 4 * b) (y * (x ^ 3 - 8 * b)) x := by
  unfold onJ0Jac
  calc
    (y * (x ^ 3 - 8 * b)) ^ 2 = y ^ 2 * (x ^ 3 - 8 * b) ^ 2 := by ring
    _ = (x ^ 3 + b) * (x ^ 3 - 8 * b) ^ 2 := by rw [h]
    _ = (x ^ 3 + 4 * b) ^ 3 + (-27 * b) * x ^ 6 := by ring

/-- Projective Jacobian form of `ψ_b : E_b → E_{-27b}` mapping `(X, Y, Z)` to
    `(X^3 + 4*b*Z^6, Y*(X^3 - 8*b*Z^6), X*Z)`. -/
theorem j0_velu_3iso_jac {R : Type*} [CommRing R] (b X Y Z : R)
    (h : onJ0Jac b X Y Z) :
    onJ0Jac (-27 * b) (X ^ 3 + 4 * b * Z ^ 6) (Y * (X ^ 3 - 8 * b * Z ^ 6)) (X * Z) := by
  unfold onJ0Jac at h ⊢
  calc
    (Y * (X ^ 3 - 8 * b * Z ^ 6)) ^ 2 = Y ^ 2 * (X ^ 3 - 8 * b * Z ^ 6) ^ 2 := by ring
    _ = (X ^ 3 + b * Z ^ 6) * (X ^ 3 - 8 * b * Z ^ 6) ^ 2 := by rw [h]
    _ = (X ^ 3 + 4 * b * Z ^ 6) ^ 3 + (-27 * b) * (X * Z) ^ 6 := by ring

/-- Dual 3-isogeny composition `ψ_{-27b} ∘ ψ_b` maps `E_b → E_{-27b} → E_{729b}`, and
    weighted rescaling `(X, Y, Z) ↦ (X, Y, 3*Z)` gives an exact isomorphism `E_{729b} ≃ E_b`. -/
theorem j0_dual_3iso_composition_returns_to_Eb {R : Type*} [CommRing R] (b X Y Z : R)
    (h : onJ0Jac b X Y Z) :
    let X1 := X ^ 3 + 4 * b * Z ^ 6
    let Y1 := Y * (X ^ 3 - 8 * b * Z ^ 6)
    let Z1 := X * Z
    let X2 := X1 ^ 3 + 4 * (-27 * b) * Z1 ^ 6
    let Y2 := Y1 * (X1 ^ 3 - 8 * (-27 * b) * Z1 ^ 6)
    let Z2 := X1 * Z1
    onJ0Jac b X2 Y2 (3 * Z2) := by
  have h1 := j0_velu_3iso_jac b X Y Z h
  have h2 := j0_velu_3iso_jac (-27 * b) (X ^ 3 + 4 * b * Z ^ 6) (Y * (X ^ 3 - 8 * b * Z ^ 6)) (X * Z) h1
  unfold onJ0Jac at h2 ⊢
  dsimp only
  calc
    (Y * (X ^ 3 - 8 * b * Z ^ 6) * ((X ^ 3 + 4 * b * Z ^ 6) ^ 3 - 8 * (-27 * b) * (X * Z) ^ 6)) ^ 2
        = ((X ^ 3 + 4 * b * Z ^ 6) ^ 3 + 4 * (-27 * b) * (X * Z) ^ 6) ^ 3 +
          (-27 * (-27 * b)) * ((X ^ 3 + 4 * b * Z ^ 6) * (X * Z)) ^ 6 := h2
    _ = ((X ^ 3 + 4 * b * Z ^ 6) ^ 3 + 4 * (-27 * b) * (X * Z) ^ 6) ^ 3 +
          b * (3 * ((X ^ 3 + 4 * b * Z ^ 6) * (X * Z))) ^ 6 := by ring

/-- Projective CM-equivariance: applying `φ(X, Y, Z) = (w*X, Y, Z)` (`w^3 = 1`) before `ψ_b`
    scales `(X1, Y1, Z1)` to `(X1, Y1, w*Z1)`, which equals `φ(X1, Y1, Z1)` up to Jacobian
    weight `(w^2)^3 = 1`, i.e., `((w^2)^2 * X1, (w^2)^3 * Y1, w^2 * (w * Z1)) = (w*X1, Y1, Z1)`. -/
theorem j0_velu_3iso_phi_equiv {R : Type*} [CommRing R] (b w X Y Z : R) (hw : w ^ 3 = 1) :
    (w * X) ^ 3 + 4 * b * Z ^ 6 = X ^ 3 + 4 * b * Z ^ 6 ∧
    Y * ((w * X) ^ 3 - 8 * b * Z ^ 6) = Y * (X ^ 3 - 8 * b * Z ^ 6) ∧
    (w * X) * Z = w * (X * Z) := by
  have hwx : (w * X) ^ 3 = X ^ 3 := by
    calc (w * X) ^ 3 = w ^ 3 * X ^ 3 := by ring
      _ = 1 * X ^ 3 := by rw [hw]
      _ = X ^ 3 := by ring
  refine ⟨by rw [hwx], by rw [hwx], by ring⟩

end B01D_2
