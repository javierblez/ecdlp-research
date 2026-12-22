import Mathlib.Tactic

/-!
Chord-difference elimination for two j = 0 Jacobian points that share
the same constant term after a common-denominator lift.
-/

/-- If two points have the same curve constant, the chord differences factor. -/
theorem j0_jac_chord_diff {R : Type*} [CommRing R]
    (U1 S1 U2 S2 c : R)
    (h1 : S1 ^ 2 = U1 ^ 3 + c)
    (h2 : S2 ^ 2 = U2 ^ 3 + c) :
    (S2 - S1) * (S2 + S1) = (U2 - U1) * (U2 ^ 2 + U2 * U1 + U1 ^ 2) := by
  have hs : S2 ^ 2 - S1 ^ 2 = U2 ^ 3 - U1 ^ 3 := by
    rw [h2, h1]
    ring
  calc
    (S2 - S1) * (S2 + S1) = S2 ^ 2 - S1 ^ 2 := by ring
    _ = U2 ^ 3 - U1 ^ 3 := hs
    _ = (U2 - U1) * (U2 ^ 2 + U2 * U1 + U1 ^ 2) := by ring
