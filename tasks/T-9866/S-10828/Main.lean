import Mathlib

namespace ECDLP.R988

/-- Projective point on the j = 0 curve `E_b : Y^2 Z = X^3 + b Z^3`. -/
def OnProjJ0 {K : Type*} [Field K] (b X Y Z : K) : Prop :=
  Y ^ 2 * Z = X ^ 3 + b * Z ^ 3

/-- Renes-Costello-Batina (2016) complete projective addition, Algorithm 1
specialised to `a = 0`, `b3 = 3 * b`: the `X`-coordinate. -/
def rcb0AddX {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) : K :=
  (X1 * Y2 + Y1 * X2) * (Y1 * Y2 - 3 * b * (Z1 * Z2))
    - (Y1 * Z2 + Z1 * Y2) * (3 * b * (X1 * Z2 + Z1 * X2))

/-- The `Y`-coordinate of the RCB-2016 `a = 0` addition. -/
def rcb0AddY {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) : K :=
  (Y1 * Y2 - 3 * b * (Z1 * Z2)) * (Y1 * Y2 + 3 * b * (Z1 * Z2))
    + (3 * (X1 * X2)) * (3 * b * (X1 * Z2 + Z1 * X2))

/-- The `Z`-coordinate of the RCB-2016 `a = 0` addition. -/
def rcb0AddZ {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) : K :=
  (Y1 * Z2 + Z1 * Y2) * (Y1 * Y2 + 3 * b * (Z1 * Z2))
    + (X1 * Y2 + Y1 * X2) * (3 * (X1 * X2))

/-- The `a = 0` RCB-2016 addition as a projective triple. -/
def rcb0Add {K : Type*} [Field K]
    (b X1 Y1 Z1 X2 Y2 Z2 : K) : K × K × K :=
  (rcb0AddX b X1 Y1 Z1 X2 Y2 Z2,
   rcb0AddY b X1 Y1 Z1 X2 Y2 Z2,
   rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2)

/-- Exact coordinatewise commutativity of the `X`-coordinate: the RCB
coordinate formulas are symmetric under swapping the two input triples. -/
lemma rcb0AddX_comm {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddX b X2 Y2 Z2 X1 Y1 Z1 = rcb0AddX b X1 Y1 Z1 X2 Y2 Z2 := by
  unfold rcb0AddX
  ring

/-- Exact coordinatewise commutativity of the `Y`-coordinate. -/
lemma rcb0AddY_comm {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddY b X2 Y2 Z2 X1 Y1 Z1 = rcb0AddY b X1 Y1 Z1 X2 Y2 Z2 := by
  unfold rcb0AddY
  ring

/-- Exact coordinatewise commutativity of the `Z`-coordinate. -/
lemma rcb0AddZ_comm {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddZ b X2 Y2 Z2 X1 Y1 Z1 = rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2 := by
  unfold rcb0AddZ
  ring

/-- Exact neutral-element action of the `X`-coordinate:
`rcb0AddX X1 Y1 Z1 (0,1,0) = Y1*X1`. -/
lemma rcb0AddX_neutral {K : Type*} [Field K] (b X1 Y1 Z1 : K) :
    rcb0AddX b X1 Y1 Z1 0 1 0 = Y1 * X1 := by
  unfold rcb0AddX
  ring

/-- Exact neutral-element action of the `Y`-coordinate. -/
lemma rcb0AddY_neutral {K : Type*} [Field K] (b X1 Y1 Z1 : K) :
    rcb0AddY b X1 Y1 Z1 0 1 0 = Y1 * Y1 := by
  unfold rcb0AddY
  ring

/-- Exact neutral-element action of the `Z`-coordinate. -/
lemma rcb0AddZ_neutral {K : Type*} [Field K] (b X1 Y1 Z1 : K) :
    rcb0AddZ b X1 Y1 Z1 0 1 0 = Y1 * Z1 := by
  unfold rcb0AddZ
  ring

/-- Exact negation-equivariance of the `X`-coordinate under the point
negation `-P = (-X, Y, -Z)`: the `X` and `Z` coordinates change sign,
the `Y` coordinate does not. -/
lemma rcb0AddX_negate {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddX b (-(X1)) Y1 (-Z1) (-(X2)) Y2 (-Z2)
      = -(rcb0AddX b X1 Y1 Z1 X2 Y2 Z2) := by
  unfold rcb0AddX
  ring

/-- Exact negation-equivariance of the `Y`-coordinate. -/
lemma rcb0AddY_negate {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddY b (-(X1)) Y1 (-Z1) (-(X2)) Y2 (-Z2)
      = rcb0AddY b X1 Y1 Z1 X2 Y2 Z2 := by
  unfold rcb0AddY
  ring

/-- Exact negation-equivariance of the `Z`-coordinate. -/
lemma rcb0AddZ_negate {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0AddZ b (-(X1)) Y1 (-Z1) (-(X2)) Y2 (-Z2)
      = -(rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2) := by
  unfold rcb0AddZ
  ring

/-- Exact inverse cancellation: `rcb0AddX P (-P) = 0` and
`rcb0AddZ P (-P) = 0` for `-P = (-X1, Y1, -Z1)`. -/
lemma rcb0AddX_inv {K : Type*} [Field K] (b X1 Y1 Z1 : K) :
    rcb0AddX b X1 Y1 Z1 (-(X1)) Y1 (-Z1) = 0 := by
  unfold rcb0AddX
  ring

/-- Exact inverse cancellation of the `Z`-coordinate. -/
lemma rcb0AddZ_inv {K : Type*} [Field K] (b X1 Y1 Z1 : K) :
    rcb0AddZ b X1 Y1 Z1 (-(X1)) Y1 (-Z1) = 0 := by
  unfold rcb0AddZ
  ring

/-- The two inverse-cancellation coordinate identities. -/
lemma rcb0Add_inv {K : Type*} [Field K] (b X1 Y1 Z1 : K) :
    rcb0AddX b X1 Y1 Z1 (-(X1)) Y1 (-Z1) = 0 ∧
    rcb0AddZ b X1 Y1 Z1 (-(X1)) Y1 (-Z1) = 0 := by
  constructor
  · exact rcb0AddX_inv b X1 Y1 Z1
  · exact rcb0AddZ_inv b X1 Y1 Z1

/-- Exact coordinatewise commutativity of the full triple:
`rcb0Add(P2, P1) = rcb0Add(P1, P2)`. -/
lemma rcb0Add_comm {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0Add b X2 Y2 Z2 X1 Y1 Z1 = rcb0Add b X1 Y1 Z1 X2 Y2 Z2 := by
  unfold rcb0Add
  rw [rcb0AddX_comm, rcb0AddY_comm, rcb0AddZ_comm]

/-- Exact neutral-element action of the full triple:
`rcb0Add((X1,Y1,Z1), (0,1,0)) = (Y1*X1, Y1*Y1, Y1*Z1)`. -/
lemma rcb0Add_neutral {K : Type*} [Field K] (b X1 Y1 Z1 : K) :
    rcb0Add b X1 Y1 Z1 0 1 0 = (Y1*X1, Y1*Y1, Y1*Z1) := by
  unfold rcb0Add
  rw [rcb0AddX_neutral, rcb0AddY_neutral, rcb0AddZ_neutral]

/-- Exact projective negation-equivariance of the full triple:
`rcb0Add(-P1, -P2) = (-X3, Y3, -Z3)` where
`(X3,Y3,Z3) = rcb0Add(P1,P2)`. -/
lemma rcb0Add_negate_triple {K : Type*} [Field K] (b X1 Y1 Z1 X2 Y2 Z2 : K) :
    rcb0Add b (-(X1)) Y1 (-Z1) (-(X2)) Y2 (-Z2) =
      (-(rcb0AddX b X1 Y1 Z1 X2 Y2 Z2),
       rcb0AddY b X1 Y1 Z1 X2 Y2 Z2,
       -(rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2)) := by
  unfold rcb0Add
  rw [rcb0AddX_negate, rcb0AddY_negate, rcb0AddZ_negate]

/-- R988 Step 2 (`H2 K`): exact coordinatewise commutativity,
neutral-element action, projective negation-equivariance, and
exact inverse cancellation of the `a = 0` RCB-2016 addition. -/
def H2 (K : Type*) [Field K] : Prop :=
  (∀ (b X1 Y1 Z1 X2 Y2 Z2 : K),
    rcb0Add b X2 Y2 Z2 X1 Y1 Z1 = rcb0Add b X1 Y1 Z1 X2 Y2 Z2) ∧
  (∀ (b X1 Y1 Z1 : K),
    rcb0Add b X1 Y1 Z1 0 1 0 = (Y1*X1, Y1*Y1, Y1*Z1)) ∧
  (∀ (b X1 Y1 Z1 X2 Y2 Z2 : K),
    rcb0Add b (-(X1)) Y1 (-Z1) (-(X2)) Y2 (-Z2) =
      (-(rcb0AddX b X1 Y1 Z1 X2 Y2 Z2),
       rcb0AddY b X1 Y1 Z1 X2 Y2 Z2,
       -(rcb0AddZ b X1 Y1 Z1 X2 Y2 Z2))) ∧
  (∀ (b X1 Y1 Z1 : K),
    rcb0AddX b X1 Y1 Z1 (-(X1)) Y1 (-Z1) = 0 ∧
    rcb0AddZ b X1 Y1 Z1 (-(X1)) Y1 (-Z1) = 0)

/-- R988 Step 2 (`H2 K`) holds over every field `K`. -/
theorem H2_proved (K : Type*) [Field K] : H2 K :=
  ⟨fun b X1 Y1 Z1 X2 Y2 Z2 => rcb0Add_comm b X1 Y1 Z1 X2 Y2 Z2,
   fun b X1 Y1 Z1 => rcb0Add_neutral b X1 Y1 Z1,
   fun b X1 Y1 Z1 X2 Y2 Z2 => rcb0Add_negate_triple b X1 Y1 Z1 X2 Y2 Z2,
   fun b X1 Y1 Z1 => rcb0Add_inv b X1 Y1 Z1⟩

end ECDLP.R988
