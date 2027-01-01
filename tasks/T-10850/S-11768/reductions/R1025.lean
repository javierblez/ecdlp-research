import Mathlib
import Mathlib.Tactic

/-! ECDLP.R1025.H2: G6-quotient birthday collision-probability conservation.

Model.  Let E_b / F_p : y^2 = x^3 + b be a prime-order j = 0 CM curve with
cofactor 1 and prime order r > 3.  The order-6 automorphism group
G6 = <-1, phi> acts freely on E_b(F_p) \ {O}, partitioning it into
N6 = (r - 1) / 6 orbits.  Consider a generic birthday walk of W steps on the
orbit space, with rational collision probability p_num / p_den.  The standard
pair-counting upper bound on the collision probability is

    2 * p_num * N6 <= W * (W - 1) * p_den,

and constant success probability is the lower bound p_den <= c * p_num.
Combining the two with 6 * N6 = r - 1 yields

    r - 1 <= 3 * c * W^2   and   r - 1 <= 6 * c * W^2.

The factor 6 is exactly the square of the sqrt(6) order-6 Pollard-rho
baseline constant: on the quotient orbit space W must grow as
Theta(sqrt((r - 1) / (6 c))) = Theta(sqrt(r)), so there is no o(sqrt(r))
speedup over the calibrated G6-quotient baseline. -/

namespace ECDLP.R1025

/-- Core integer conservation theorem: the G6-orbit pair-counting collision
bound and constant success probability force the two square-root floors. -/
theorem H2_proof (r W N6 c p_num p_den : ℕ)
    (h6 : r - 1 = 6 * N6)
    (hpden : 1 ≤ p_den)
    (_hc : 1 ≤ c)
    (hcoll : 2 * p_num * N6 ≤ W * (W - 1) * p_den)
    (hsucc : p_den ≤ c * p_num) :
    r - 1 ≤ 3 * c * W * W ∧ r - 1 ≤ 6 * c * W * W := by
  -- Constant success forces positive collision-probability numerator.
  have hpnum : 1 ≤ p_num := by
    by_contra h
    have hzero : p_num = 0 := by omega
    rw [hzero] at hsucc
    omega
  -- W - 1 <= W, hence W * (W - 1) <= W^2 (valid also at W = 0).
  have hWle : W - 1 ≤ W := Nat.sub_le W 1
  have hWsq : W * (W - 1) ≤ W * W := Nat.mul_le_mul_left W hWle
  -- Multiply the collision bound by 3 to expose 6 * N6 = r - 1.
  have h3coll : 3 * (2 * p_num * N6) ≤ 3 * (W * (W - 1) * p_den) :=
    Nat.mul_le_mul_left 3 hcoll
  have hleft : 3 * (2 * p_num * N6) = (r - 1) * p_num := by
    rw [h6]
    ring
  have hright : 3 * (W * (W - 1) * p_den) ≤ 3 * (W * W * p_den) := by
    exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right p_den hWsq)
  -- Replace p_den by its constant-success upper bound c * p_num.
  have hmul : (r - 1) * p_num ≤ (3 * c * W * W) * p_num := by
    calc (r - 1) * p_num
        = 3 * (2 * p_num * N6) := hleft.symm
      _ ≤ 3 * (W * (W - 1) * p_den) := h3coll
      _ ≤ 3 * (W * W * p_den) := hright
      _ ≤ 3 * (W * W * (c * p_num)) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left (W * W) hsucc)
      _ = (3 * c * W * W) * p_num := by ring
  -- Cancel the positive numerator p_num.
  have h1 : r - 1 ≤ 3 * c * W * W :=
    Nat.le_of_mul_le_mul_right hmul (by omega)
  -- The weaker baseline floor follows by monotonicity 3 <= 6.
  have h2 : r - 1 ≤ 6 * c * W * W := by
    have hstep : 3 * c * W * W ≤ 6 * c * W * W := by
      have hm := Nat.mul_le_mul_right (c * W * W) (show 3 ≤ 6 by norm_num)
      simpa [Nat.mul_assoc] using hm
    exact le_trans h1 hstep
  exact ⟨h1, h2⟩

/-- Main statement `ECDLP.R1025.H2`. -/
theorem H2 (r W N6 c p_num p_den : ℕ)
    (h6 : r - 1 = 6 * N6)
    (hpden : 1 ≤ p_den)
    (hc : 1 ≤ c)
    (hcoll : 2 * p_num * N6 ≤ W * (W - 1) * p_den)
    (hsucc : p_den ≤ c * p_num) :
    r - 1 ≤ 3 * c * W * W ∧ r - 1 ≤ 6 * c * W * W :=
  H2_proof r W N6 c p_num p_den h6 hpden hc hcoll hsucc

/-- Alias `ECDLP.R1025.main` for pipeline compatibility. -/
theorem main (r W N6 c p_num p_den : ℕ)
    (h6 : r - 1 = 6 * N6)
    (hpden : 1 ≤ p_den)
    (hc : 1 ≤ c)
    (hcoll : 2 * p_num * N6 ≤ W * (W - 1) * p_den)
    (hsucc : p_den ≤ c * p_num) :
    r - 1 ≤ 3 * c * W * W ∧ r - 1 ≤ 6 * c * W * W :=
  H2 r W N6 c p_num p_den h6 hpden hc hcoll hsucc

end ECDLP.R1025

/-- Root-level compatibility alias for `ECDLP.R1025.H2`. -/
theorem ECDLP_R1025_H2 (r W N6 c p_num p_den : ℕ)
    (h6 : r - 1 = 6 * N6)
    (hpden : 1 ≤ p_den)
    (hc : 1 ≤ c)
    (hcoll : 2 * p_num * N6 ≤ W * (W - 1) * p_den)
    (hsucc : p_den ≤ c * p_num) :
    r - 1 ≤ 3 * c * W * W ∧ r - 1 ≤ 6 * c * W * W :=
  ECDLP.R1025.H2 r W N6 c p_num p_den h6 hpden hc hcoll hsucc
