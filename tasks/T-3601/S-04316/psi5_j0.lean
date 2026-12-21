import Mathlib.Tactic.Ring

variable {R : Type*} [CommRing R]

/-- The j = 0 two-division polynomial psi_2 = 2y. -/
def psi2_j0 (y : R) : R := 2 * y

/-- The j = 0 three-division polynomial psi_3 = 3x^4 + 12 b x. -/
def psi3_j0 (b x : R) : R := 3 * x ^ 4 + 12 * b * x

/-- The j = 0 four-division polynomial psi_4 = 4y (x^6 + 20 b x^3 - 8 b^2). -/
def psi4_j0 (b x y : R) : R := 4 * y * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2)

/-- The j = 0 five-division polynomial. -/
def psi5_j0 (b x : R) : R :=
  5 * x ^ 12 + 380 * b * x ^ 9 - 240 * b ^ 2 * x ^ 6 - 1600 * b ^ 3 * x ^ 3 - 256 * b ^ 4

/-- On y^2 = x^3 + b, the Silverman recurrence gives psi_5. -/
theorem psi5_j0_recurrence (b x y : R) (hy : y ^ 2 = x ^ 3 + b) :
    psi4_j0 b x y * psi2_j0 y ^ 3 - psi3_j0 b x ^ 3 = psi5_j0 b x := by
  have hpow :
      psi4_j0 b x y * psi2_j0 y ^ 3 - psi3_j0 b x ^ 3 =
        32 * (y ^ 2) ^ 2 * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) -
          (3 * x ^ 4 + 12 * b * x) ^ 3 := by
    unfold psi4_j0 psi2_j0 psi3_j0
    ring
  rw [hpow, hy]
  unfold psi5_j0
  ring

/-- If w^3 = 1, then psi_5 is invariant under x |-> w x. -/
theorem psi5_j0_g3_invariance (b w x : R) (hw : w ^ 3 = 1) :
    psi5_j0 b (w * x) = psi5_j0 b x := by
  have hw6 : w ^ 6 = 1 := by
    calc
      w ^ 6 = (w ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hw]; ring
  have hw9 : w ^ 9 = 1 := by
    calc
      w ^ 9 = (w ^ 3) ^ 3 := by ring
      _ = 1 := by rw [hw]; ring
  have hw12 : w ^ 12 = 1 := by
    calc
      w ^ 12 = (w ^ 3) ^ 4 := by ring
      _ = 1 := by rw [hw]; ring
  unfold psi5_j0
  ring_nf
  rw [hw12, hw9, hw6, hw]
  ring

/-- Weight-24 homogeneity under the sextic scaling x |-> t^2 x and b |-> t^6 b. -/
theorem psi5_j0_sextic_homogeneity (b x t : R) :
    psi5_j0 (t ^ 6 * b) (t ^ 2 * x) = t ^ 24 * psi5_j0 b x := by
  unfold psi5_j0
  ring
