import Mathlib.Tactic

/-!
Jacobian addition closure on a j = 0 curve after a common-denominator lift.
The output uses Z3 = H, so the curve equation is Y3^2 = X3^3 + B H^6.
-/

/-- The Jacobian chord sum of two lifted points stays on the curve. -/
theorem j0_jac_add_on_curve {R : Type*} [CommRing R]
    (U1 S1 U2 S2 B H Rc X3 Y3 : R)
    (h1 : S1 ^ 2 = U1 ^ 3 + B)
    (h2 : S2 ^ 2 = U2 ^ 3 + B)
    (hH : H = U2 - U1)
    (hR : Rc = S2 - S1)
    (hX : X3 = Rc ^ 2 - H ^ 3 - 2 * H ^ 2 * U1)
    (hY : Y3 = Rc * (H ^ 2 * U1 - X3) - S1 * H ^ 3) :
    Y3 ^ 2 = X3 ^ 3 + B * H ^ 6 := by
  have hB : B = S1 ^ 2 - U1 ^ 3 := by
    rw [h1]
    ring
  have hchord :
      2 * S1 * Rc + Rc ^ 2 =
        3 * U1 ^ 2 * H + 3 * U1 * H ^ 2 + H ^ 3 := by
    have hdiff : S2 ^ 2 - S1 ^ 2 = U2 ^ 3 - U1 ^ 3 := by
      rw [h1, h2]
      ring
    have hS : S2 = S1 + Rc := by
      rw [hR]
      ring
    have hU : U2 = U1 + H := by
      rw [hH]
      ring
    calc
      2 * S1 * Rc + Rc ^ 2 = S2 ^ 2 - S1 ^ 2 := by
        rw [hS]
        ring
      _ = U2 ^ 3 - U1 ^ 3 := hdiff
      _ = 3 * U1 ^ 2 * H + 3 * U1 * H ^ 2 + H ^ 3 := by
        rw [hU]
        ring
  have hRc2 : Rc ^ 2 = 3 * U1 ^ 2 * H + 3 * U1 * H ^ 2 + H ^ 3 - 2 * S1 * Rc := by
    linear_combination hchord
  have hX' : X3 = 3 * U1 ^ 2 * H + U1 * H ^ 2 - 2 * S1 * Rc := by
    rw [hX, hRc2]
    ring
  have hRc3 :
      Rc ^ 3 = Rc * (3 * U1 ^ 2 * H + 3 * U1 * H ^ 2 + H ^ 3 - 2 * S1 * Rc) := by
    calc
      Rc ^ 3 = Rc ^ 2 * Rc := by ring
      _ = (3 * U1 ^ 2 * H + 3 * U1 * H ^ 2 + H ^ 3 - 2 * S1 * Rc) * Rc := by
        rw [hRc2]
      _ = Rc * (3 * U1 ^ 2 * H + 3 * U1 * H ^ 2 + H ^ 3 - 2 * S1 * Rc) := by
        ring
  have hRc4 :
      Rc ^ 4 =
        (3 * U1 ^ 2 * H + 3 * U1 * H ^ 2 + H ^ 3 - 2 * S1 * Rc) ^ 2 := by
    calc
      Rc ^ 4 = (Rc ^ 2) ^ 2 := by ring
      _ = (3 * U1 ^ 2 * H + 3 * U1 * H ^ 2 + H ^ 3 - 2 * S1 * Rc) ^ 2 := by
        rw [hRc2]
  rw [hY, hX', hB]
  ring_nf
  rw [hRc4, hRc3, hRc2]
  ring_nf
  rw [hRc2]
  ring
