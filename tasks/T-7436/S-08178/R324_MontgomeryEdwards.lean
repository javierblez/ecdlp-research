import Mathlib.Tactic

namespace ECDLP.R324

section MontgomeryEdwards

variable {F : Type*} [Field F]

/-- Montgomery curve `B v^2 = u^3 + A u^2 + u`. -/
def MontEq (A B u v : F) : Prop :=
  B * v ^ 2 = u ^ 3 + A * u ^ 2 + u

/-- Twisted Edwards curve `a x^2 + y^2 = 1 + d x^2 y^2`. -/
def EdwardsEq (a d x y : F) : Prop :=
  a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2

/-- Birational x-coordinate map `u ↦ x = u/v`. -/
def mapX (u v : F) : F :=
  u / v

/-- Birational y-coordinate map `u ↦ y = (u - 1)/(u + 1)`. -/
def mapY (u : F) : F :=
  (u - 1) / (u + 1)

/-- `ECDLP.R324.H2`: the Montgomery-to-Edwards birational map
`x = u/v`, `y = (u - 1)/(u + 1)` takes a point on
`B v^2 = u^3 + A u^2 + u` to a point on the twisted Edwards curve with
`a = (A + 2)/B` and `d = (A - 2)/B` whenever `B v (u + 1) ≠ 0`. -/
theorem H2 (A B u v : F) (hB : B ≠ 0) (hv : v ≠ 0) (hu : u + 1 ≠ 0)
    (h : MontEq A B u v) :
    EdwardsEq ((A + 2) / B) ((A - 2) / B) (mapX u v) (mapY u) := by
  unfold MontEq at h
  unfold EdwardsEq mapX mapY
  field_simp [hB, hv, hu]
  linear_combination (-4 * u) * h

/-- The x-coordinate map is unchanged by replacing `v` by `-v`. -/
theorem mapX_neg_v (u v : F) : mapX u (-v) = -mapX u v := by
  unfold mapX
  ring

end MontgomeryEdwards

end ECDLP.R324
