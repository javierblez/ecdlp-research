import Mathlib
import Mathlib.Tactic

/-! ECDLP.R1025.H3: G6-quotient circuit gate-count and energy conservation.

Model.  Let E_b / F_p : y^2 = x^3 + b be a prime-order j = 0 CM curve with
cofactor 1 and prime order r > 3.  The order-6 automorphism group
G6 = <-1, phi> acts freely on E_b(F_p) \ {O}, partitioning it into
N6 = (r - 1) / 6 orbits, and the calibrated order-6 Pollard-rho baseline
satisfies the birthday work floor r - 1 <= 6 * c * W^2.

Let G_step be the gate count per walk step, e_gate the energy per gate,
G_tot the total gate budget and E_tot the total energy budget.  The circuit
accounting hypotheses W * G_step <= G_tot and e_gate * G_tot <= E_tot
propagate the orbit-space work floor to the four conservation bounds

  G_step^2 (r - 1) <= 6 c G_tot^2,
  r - 1             <= 6 c G_tot^2,
  (e_gate G_step)^2 (r - 1) <= 6 c E_tot^2,
  r - 1             <= 6 c E_tot^2.

All four are proved as pure natural-number inequalities with zero sorry and
zero custom axioms. -/

namespace ECDLP.R1025

private lemma one_le_sq {x : ℕ} (hx : 1 ≤ x) : 1 ≤ x * x := by
  exact Nat.mul_le_mul hx hx

/-- Core integer conservation theorem for gate count and energy. -/
theorem H3_proof (r W c G_step e_gate G_tot E_tot : ℕ)
    (h6 : r - 1 ≤ 6 * c * W * W)
    (hG : 1 ≤ G_step)
    (he : 1 ≤ e_gate)
    (hWG : W * G_step ≤ G_tot)
    (heGE : e_gate * G_tot ≤ E_tot) :
    G_step * G_step * (r - 1) ≤ 6 * c * G_tot * G_tot ∧
    r - 1 ≤ 6 * c * G_tot * G_tot ∧
    (e_gate * G_step) * (e_gate * G_step) * (r - 1) ≤ 6 * c * E_tot * E_tot ∧
    r - 1 ≤ 6 * c * E_tot * E_tot := by
  -- (1) Gate-count conservation: multiply the work floor by G_step^2.
  have hstage1 : (r - 1) * (G_step * G_step) ≤
      (6 * c * W * W) * (G_step * G_step) :=
    Nat.mul_le_mul_right (G_step * G_step) h6
  have hsqWG : (W * G_step) * (W * G_step) ≤ G_tot * G_tot :=
    Nat.mul_le_mul hWG hWG
  have hbound1 : G_step * G_step * (r - 1) ≤ 6 * c * G_tot * G_tot := by
    calc
      G_step * G_step * (r - 1) = (r - 1) * (G_step * G_step) := by ring
      _ ≤ (6 * c * W * W) * (G_step * G_step) := hstage1
      _ = 6 * c * ((W * G_step) * (W * G_step)) := by ring
      _ ≤ 6 * c * (G_tot * G_tot) := Nat.mul_le_mul_left (6 * c) hsqWG
      _ = 6 * c * G_tot * G_tot := by ring
  -- (2) Remove the positive prefactor G_step^2 >= 1.
  have hGsq : 1 ≤ G_step * G_step := one_le_sq hG
  have hbound2 : r - 1 ≤ 6 * c * G_tot * G_tot := by
    calc
      r - 1 = 1 * (r - 1) := by ring
      _ ≤ (G_step * G_step) * (r - 1) :=
          Nat.mul_le_mul_right (r - 1) hGsq
      _ = G_step * G_step * (r - 1) := by ring
      _ ≤ 6 * c * G_tot * G_tot := hbound1
  -- (3) Energy conservation: multiply the gate bound by e_gate^2 and use
  --     the per-gate energy coupling e_gate * G_tot <= E_tot.
  have hestage : (G_step * G_step * (r - 1)) * (e_gate * e_gate) ≤
      (6 * c * G_tot * G_tot) * (e_gate * e_gate) :=
    Nat.mul_le_mul_right (e_gate * e_gate) hbound1
  have hesq : (e_gate * G_tot) * (e_gate * G_tot) ≤ E_tot * E_tot :=
    Nat.mul_le_mul heGE heGE
  have hbound3 : (e_gate * G_step) * (e_gate * G_step) * (r - 1) ≤
      6 * c * E_tot * E_tot := by
    calc
      (e_gate * G_step) * (e_gate * G_step) * (r - 1)
          = (G_step * G_step * (r - 1)) * (e_gate * e_gate) := by ring
      _ ≤ (6 * c * G_tot * G_tot) * (e_gate * e_gate) := hestage
      _ = 6 * c * ((e_gate * G_tot) * (e_gate * G_tot)) := by ring
      _ ≤ 6 * c * (E_tot * E_tot) := Nat.mul_le_mul_left (6 * c) hesq
      _ = 6 * c * E_tot * E_tot := by ring
  -- (4) Remove the positive prefactor (e_gate * G_step)^2 >= 1.
  have heGsq : 1 ≤ (e_gate * G_step) * (e_gate * G_step) :=
    one_le_sq (Nat.mul_le_mul he hG)
  have hbound4 : r - 1 ≤ 6 * c * E_tot * E_tot := by
    calc
      r - 1 = 1 * (r - 1) := by ring
      _ ≤ ((e_gate * G_step) * (e_gate * G_step)) * (r - 1) :=
          Nat.mul_le_mul_right (r - 1) heGsq
      _ = (e_gate * G_step) * (e_gate * G_step) * (r - 1) := by ring
      _ ≤ 6 * c * E_tot * E_tot := hbound3
  exact ⟨hbound1, hbound2, hbound3, hbound4⟩

/-- Main statement `ECDLP.R1025.H3`. -/
theorem H3 (r W c G_step e_gate G_tot E_tot : ℕ)
    (h6 : r - 1 ≤ 6 * c * W * W)
    (hG : 1 ≤ G_step)
    (he : 1 ≤ e_gate)
    (hWG : W * G_step ≤ G_tot)
    (heGE : e_gate * G_tot ≤ E_tot) :
    G_step * G_step * (r - 1) ≤ 6 * c * G_tot * G_tot ∧
    r - 1 ≤ 6 * c * G_tot * G_tot ∧
    (e_gate * G_step) * (e_gate * G_step) * (r - 1) ≤ 6 * c * E_tot * E_tot ∧
    r - 1 ≤ 6 * c * E_tot * E_tot :=
  H3_proof r W c G_step e_gate G_tot E_tot h6 hG he hWG heGE

/-- Alias `ECDLP.R1025.main` for pipeline compatibility. -/
theorem main (r W c G_step e_gate G_tot E_tot : ℕ)
    (h6 : r - 1 ≤ 6 * c * W * W)
    (hG : 1 ≤ G_step)
    (he : 1 ≤ e_gate)
    (hWG : W * G_step ≤ G_tot)
    (heGE : e_gate * G_tot ≤ E_tot) :
    G_step * G_step * (r - 1) ≤ 6 * c * G_tot * G_tot ∧
    r - 1 ≤ 6 * c * G_tot * G_tot ∧
    (e_gate * G_step) * (e_gate * G_step) * (r - 1) ≤ 6 * c * E_tot * E_tot ∧
    r - 1 ≤ 6 * c * E_tot * E_tot :=
  H3 r W c G_step e_gate G_tot E_tot h6 hG he hWG heGE

end ECDLP.R1025

/-- Root-level compatibility alias for `ECDLP.R1025.H3`. -/
theorem ECDLP_R1025_H3 (r W c G_step e_gate G_tot E_tot : ℕ)
    (h6 : r - 1 ≤ 6 * c * W * W)
    (hG : 1 ≤ G_step)
    (he : 1 ≤ e_gate)
    (hWG : W * G_step ≤ G_tot)
    (heGE : e_gate * G_tot ≤ E_tot) :
    G_step * G_step * (r - 1) ≤ 6 * c * G_tot * G_tot ∧
    r - 1 ≤ 6 * c * G_tot * G_tot ∧
    (e_gate * G_step) * (e_gate * G_step) * (r - 1) ≤ 6 * c * E_tot * E_tot ∧
    r - 1 ≤ 6 * c * E_tot * E_tot :=
  ECDLP.R1025.H3 r W c G_step e_gate G_tot E_tot h6 hG he hWG heGE
