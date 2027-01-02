import Mathlib.Tactic

namespace ECDLP
namespace R1133

/-! # R1133 Step 1: 2D GLV decomposition and quotient-space conservation (`ECDLP.R1133.H1`)

General prime-field setting (exact family/model assumptions, evidence status:
proved algebraic work-conservation barrier/reduction component):
* $E/\mathbb{F}_p : y^2 = x^3 + a x + b$ ($p>3$, $4a^3+27b^2\not\equiv0\pmod p$)
  with prime-order subgroup $\langle P\rangle$ of order $r$.
* A 2D GLV scalar decomposition $n\equiv k_1+k_2\lambda\pmod r$ uses
  coordinate bounds $B_1,B_2\in\mathbb N$ covering the subgroup:
  `B1 * B2 >= r`.
* Any 2D MITM/BSGS solver with `W1 >= B1`, `W2 >= B2`, and
  `W2D >= W1 + W2` satisfies `W1 * W2 >= r` and `W2D^2 >= 4 * r`.
* If an automorphism/endomorphism quotient of order $m\ge1$ reduces the
  effective search space to `R_eff` with `m * R_eff >= r` and effective work
  `W_eq^2 >= R_eff`, then `m * W_eq^2 >= r`.
-/

/-- Natural-number AM-GM: `4*W1*W2 <= (W1+W2)^2`. -/
lemma four_mul_le_sq_add (W1 W2 : Nat) : 4 * W1 * W2 <= (W1 + W2) ^ 2 := by
  rcases le_total W1 W2 with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hEq : 4 * W1 * (W1 + d) + d ^ 2 = (W1 + (W1 + d)) ^ 2 := by ring
    rw [← hEq]
    exact Nat.le_add_right _ _
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hEq : 4 * (W2 + d) * W2 + d ^ 2 = ((W2 + d) + W2) ^ 2 := by ring
    rw [← hEq]
    exact Nat.le_add_right _ _

/-- `ECDLP.R1133.H1`: 2D GLV/BSGS and quotient-space conservation. -/
theorem H1 (r m B1 B2 W1 W2 W2D R_eff W_eq : Nat)
    (hcover : B1 * B2 >= r)
    (hW1 : W1 >= B1)
    (hW2 : W2 >= B2)
    (hW : W2D >= W1 + W2)
    (_hm : m >= 1)
    (h_eff_cover : m * R_eff >= r)
    (h_eff : W_eq ^ 2 >= R_eff) :
    W1 * W2 >= r ∧ W2D ^ 2 >= 4 * r ∧ m * W_eq ^ 2 >= r := by
  -- Product of the two work bounds covers the subgroup.
  have h12 : B1 * B2 <= W1 * W2 := Nat.mul_le_mul hW1 hW2
  have hprod : W1 * W2 >= r := le_trans hcover h12
  -- 2D work AM-GM lower bound.
  have hamgm : 4 * W1 * W2 <= (W1 + W2) ^ 2 :=
    four_mul_le_sq_add W1 W2
  have hsq_sum : (W1 + W2) ^ 2 <= W2D ^ 2 :=
    Nat.pow_le_pow_left hW 2
  have h4r : 4 * r <= 4 * (W1 * W2) :=
    Nat.mul_le_mul_left 4 hprod
  have h4eq : 4 * (W1 * W2) = 4 * W1 * W2 := by ring
  have h2d : W2D ^ 2 >= 4 * r :=
    le_trans h4r (le_trans (le_of_eq h4eq) (le_trans hamgm hsq_sum))
  -- Quotient-space conservation.
  have hmul : m * R_eff <= m * W_eq ^ 2 :=
    Nat.mul_le_mul_left m h_eff
  have hquot : m * W_eq ^ 2 >= r := le_trans h_eff_cover hmul
  exact ⟨hprod, h2d, hquot⟩

/-- `main` alias for `H1`. -/
theorem main (r m B1 B2 W1 W2 W2D R_eff W_eq : Nat)
    (hcover : B1 * B2 >= r)
    (hW1 : W1 >= B1)
    (hW2 : W2 >= B2)
    (hW : W2D >= W1 + W2)
    (hm : m >= 1)
    (h_eff_cover : m * R_eff >= r)
    (h_eff : W_eq ^ 2 >= R_eff) :
    W1 * W2 >= r ∧ W2D ^ 2 >= 4 * r ∧ m * W_eq ^ 2 >= r :=
  H1 r m B1 B2 W1 W2 W2D R_eff W_eq hcover hW1 hW2 hW hm
    h_eff_cover h_eff

end R1133
end ECDLP
