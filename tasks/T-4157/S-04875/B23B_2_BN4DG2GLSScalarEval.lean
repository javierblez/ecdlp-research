import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Ring

namespace B23B_2

def rBN (u : ℤ) : ℤ := 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- Barreto-Naehrig 4D `G_2` GLS Frobenius Scalar Evaluation, Basis-Vector Kernel Annihilation,
    and Babai Lattice-Shift Invariance in ANY `AddCommGroup G` (`ψ(Q) = (6*u^2)•Q`, `r_BN(u)•Q = 0`). -/
theorem bn_4d_g2_gls_eval_and_babai {G : Type*} [AddCommGroup G] (ψ : G →+ G) (u : ℤ) (Q : G)
    (hψ : ψ Q = (6 * u ^ 2) • Q) (hr : rBN u • Q = 0) (k c0 c1 c2 c3 : ℤ) :
    let pb := 6 * u ^ 2
    let eval4 := fun (a0 a1 a2 a3 : ℤ) => a0 • Q + a1 • ψ Q + a2 • ψ^[2] Q + a3 • ψ^[3] Q
    (∀ a0 a1 a2 a3 : ℤ, eval4 a0 a1 a2 a3 = (a0 + a1 * pb + a2 * pb ^ 2 + a3 * pb ^ 3) • Q) ∧
    (eval4 (u + 1) u u (-2 * u) = 0 ∧
     eval4 (2 * u + 1) (-u) (-u - 1) (-u) = 0 ∧
     eval4 (2 * u) (2 * u + 1) (2 * u + 1) (2 * u + 1) = 0 ∧
     eval4 (2 * u) (u + 1) (-u) u = 0) ∧
    (eval4
      (k - c0 * (u + 1) - c1 * (2 * u + 1) - c2 * (2 * u) - c3 * (2 * u))
      (-c0 * u - c1 * (-u) - c2 * (2 * u + 1) - c3 * (u + 1))
      (-c0 * u - c1 * (-u - 1) - c2 * (2 * u + 1) - c3 * (-u))
      (-c0 * (-2 * u) - c1 * (-u) - c2 * (2 * u + 1) - c3 * u) = k • Q) := by
  dsimp only
  have hψ2 : ψ^[2] Q = ((6 * u ^ 2) ^ 2) • Q := by
    change ψ (ψ Q) = ((6 * u ^ 2) ^ 2) • Q
    rw [hψ, map_zsmul, hψ, ← mul_zsmul]
    congr 1; ring
  have hψ3 : ψ^[3] Q = ((6 * u ^ 2) ^ 3) • Q := by
    change ψ (ψ^[2] Q) = ((6 * u ^ 2) ^ 3) • Q
    rw [hψ2, map_zsmul, hψ, ← mul_zsmul]
    congr 1; ring
  have heval : ∀ a0 a1 a2 a3 : ℤ,
      a0 • Q + a1 • ψ Q + a2 • ψ^[2] Q + a3 • ψ^[3] Q =
        (a0 + a1 * (6 * u ^ 2) + a2 * (6 * u ^ 2) ^ 2 + a3 * (6 * u ^ 2) ^ 3) • Q := by
    intro a0 a1 a2 a3
    rw [hψ, hψ2, hψ3, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, add_zsmul, add_zsmul, add_zsmul]
  have hann : ∀ (m : ℤ), (m * rBN u) • Q = 0 := fun m => by rw [mul_zsmul, hr, zsmul_zero]
  have hv0 : (u + 1) + u * (6 * u ^ 2) + u * (6 * u ^ 2) ^ 2 + (-2 * u) * (6 * u ^ 2) ^ 3 =
      (-12 * u ^ 3 + 12 * u ^ 2 - 5 * u + 1) * rBN u := by unfold rBN; ring
  have hv1 : (2 * u + 1) + (-u) * (6 * u ^ 2) + (-u - 1) * (6 * u ^ 2) ^ 2 + (-u) * (6 * u ^ 2) ^ 3 =
      (-6 * u ^ 3 + 6 * u ^ 2 - 4 * u + 1) * rBN u := by unfold rBN; ring
  have hv2 : (2 * u) + (2 * u + 1) * (6 * u ^ 2) + (2 * u + 1) * (6 * u ^ 2) ^ 2 + (2 * u + 1) * (6 * u ^ 2) ^ 3 =
      (12 * u ^ 3 - 6 * u ^ 2 + 2 * u) * rBN u := by unfold rBN; ring
  have hv3 : (2 * u) + (u + 1) * (6 * u ^ 2) + (-u) * (6 * u ^ 2) ^ 2 + u * (6 * u ^ 2) ^ 3 =
      (6 * u ^ 3 - 6 * u ^ 2 + 2 * u) * rBN u := by unfold rBN; ring
  refine ⟨heval, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [heval, hv0]; exact hann _
  · rw [heval, hv1]; exact hann _
  · rw [heval, hv2]; exact hann _
  · rw [heval, hv3]; exact hann _
  · rw [heval]
    set q0 := -12 * u ^ 3 + 12 * u ^ 2 - 5 * u + 1
    set q1 := -6 * u ^ 3 + 6 * u ^ 2 - 4 * u + 1
    set q2 := 12 * u ^ 3 - 6 * u ^ 2 + 2 * u
    set q3 := 6 * u ^ 3 - 6 * u ^ 2 + 2 * u
    have hshift :
        (k - c0 * (u + 1) - c1 * (2 * u + 1) - c2 * (2 * u) - c3 * (2 * u)) +
        (-c0 * u - c1 * (-u) - c2 * (2 * u + 1) - c3 * (u + 1)) * (6 * u ^ 2) +
        (-c0 * u - c1 * (-u - 1) - c2 * (2 * u + 1) - c3 * (-u)) * (6 * u ^ 2) ^ 2 +
        (-c0 * (-2 * u) - c1 * (-u) - c2 * (2 * u + 1) - c3 * u) * (6 * u ^ 2) ^ 3 =
        k + (-(c0 * q0 + c1 * q1 + c2 * q2 + c3 * q3)) * rBN u := by
      unfold q0 q1 q2 q3 rBN; ring
    rw [hshift, add_zsmul, hann, add_zero]

end B23B_2
