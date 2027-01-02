import Mathlib

namespace ECDLP
namespace R1030

/-- Auxiliary form of the lift-precision work conservation used by `H3`. -/
lemma h2_aux (s c W_base d W_fg : Nat)
    (hs : s <= 6 * c * W_base ^ 2)
    (hd : 1 <= d)
    (hfg : d * W_base <= W_fg) :
    d ^ 2 * s <= 6 * c * W_fg ^ 2 ∧ s <= 6 * c * W_fg ^ 2 := by
  -- `W_base <= d * W_base <= W_fg`.
  have hwb1 : W_base * 1 <= W_base * d :=
    Nat.mul_le_mul_left W_base (by simpa using hd)
  have hwb : W_base <= d * W_base := by
    calc
      W_base = W_base * 1 := by ring
      _ <= W_base * d := hwb1
      _ = d * W_base := by ring
  have hwb_fg : W_base <= W_fg := le_trans hwb hfg
  have hwb2 : W_base ^ 2 <= W_fg ^ 2 :=
    Nat.pow_le_pow_left hwb_fg 2
  have hB2 : 6 * c * W_base ^ 2 <= 6 * c * W_fg ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hwb2
  -- Squared lift-precision work transfer.
  have hmul : d ^ 2 * s <= d ^ 2 * (6 * c * W_base ^ 2) :=
    Nat.mul_le_mul_left (d ^ 2) hs
  have hterm : d ^ 2 * (6 * c * W_base ^ 2) <= 6 * c * W_fg ^ 2 := by
    have hprod2 : (d * W_base) ^ 2 <= W_fg ^ 2 :=
      Nat.pow_le_pow_left hfg 2
    have hEq : d ^ 2 * (6 * c * W_base ^ 2) = (6 * c) * ((d * W_base) ^ 2) := by ring
    rw [hEq]
    exact Nat.mul_le_mul_left (6 * c) hprod2
  exact ⟨le_trans hmul hterm, Nat.le_trans hs hB2⟩

/-- `ECDLP.R1030.H3`: G_6-quotient truncated-series field-work
conservation.

For natural numbers `r`, `c`, `W_base`, `d`, `W_fg`, `C_ser`, `W_tot`,
assume
* `r - 1 <= 6 * c * W_base ^ 2`,
* `1 <= d`,
* `1 <= C_ser`,
* `d * W_base <= W_fg`, and
* `C_ser * W_fg <= W_tot`.
Then
* `(C_ser * d) ^ 2 * (r - 1) <= 6 * c * W_tot ^ 2`, and
* `r - 1 <= 6 * c * W_tot ^ 2`.
-/
theorem H3 (r c W_base d W_fg C_ser W_tot : Nat)
    (h_base : r - 1 <= 6 * c * W_base ^ 2)
    (hd : 1 <= d)
    (hCser : 1 <= C_ser)
    (h_fg : d * W_base <= W_fg)
    (h_ser : C_ser * W_fg <= W_tot) :
    (C_ser * d) ^ 2 * (r - 1) <= 6 * c * W_tot ^ 2 ∧
      r - 1 <= 6 * c * W_tot ^ 2 := by
  rcases h2_aux (r - 1) c W_base d W_fg h_base hd h_fg with ⟨hA, hB⟩
  -- `W_fg <= C_ser * W_fg <= W_tot`.
  have hWf : W_fg <= C_ser * W_fg := by
    calc
      W_fg = W_fg * 1 := by ring
      _ <= W_fg * C_ser := Nat.mul_le_mul_left W_fg hCser
      _ = C_ser * W_fg := by ring
  have hWfg_le_Wtot : W_fg <= W_tot := le_trans hWf h_ser
  have hWfg_sq_le_Wtot_sq : W_fg ^ 2 <= W_tot ^ 2 :=
    Nat.pow_le_pow_left hWfg_le_Wtot 2
  -- First conjunct: `(C_ser * d) ^ 2 * (r - 1) <= 6 * c * W_tot ^ 2`.
  have h1 : (C_ser * d) ^ 2 * (r - 1) <= 6 * c * (C_ser * W_fg) ^ 2 := by
    calc
      (C_ser * d) ^ 2 * (r - 1) = C_ser ^ 2 * (d ^ 2 * (r - 1)) := by ring
      _ <= C_ser ^ 2 * (6 * c * W_fg ^ 2) := Nat.mul_le_mul_left (C_ser ^ 2) hA
      _ = 6 * c * (C_ser * W_fg) ^ 2 := by ring
  have hser_sq : (C_ser * W_fg) ^ 2 <= W_tot ^ 2 :=
    Nat.pow_le_pow_left h_ser 2
  have h1' : 6 * c * (C_ser * W_fg) ^ 2 <= 6 * c * W_tot ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hser_sq
  have hA' : (C_ser * d) ^ 2 * (r - 1) <= 6 * c * W_tot ^ 2 := le_trans h1 h1'
  -- Second conjunct: `r - 1 <= 6 * c * W_tot ^ 2`.
  have hB' : r - 1 <= 6 * c * W_tot ^ 2 := by
    have hfg2 : 6 * c * W_fg ^ 2 <= 6 * c * W_tot ^ 2 :=
      Nat.mul_le_mul_left (6 * c) hWfg_sq_le_Wtot_sq
    exact Nat.le_trans hB hfg2
  exact ⟨hA', hB'⟩

/-- `main` alias for `H3`. -/
theorem main (r c W_base d W_fg C_ser W_tot : Nat)
    (h_base : r - 1 <= 6 * c * W_base ^ 2)
    (hd : 1 <= d)
    (hCser : 1 <= C_ser)
    (h_fg : d * W_base <= W_fg)
    (h_ser : C_ser * W_fg <= W_tot) :
    (C_ser * d) ^ 2 * (r - 1) <= 6 * c * W_tot ^ 2 ∧
      r - 1 <= 6 * c * W_tot ^ 2 :=
  H3 r c W_base d W_fg C_ser W_tot h_base hd hCser h_fg h_ser

end R1030
end ECDLP
