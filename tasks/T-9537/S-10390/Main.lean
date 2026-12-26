import Mathlib.Tactic

/-!
# R1075-3 / T-9537: strict affine chord-addition equivariance under psi_u

Over any field `K`, define the affine chord-addition slope
`chordSlope x1 y1 x2 y2 = (y2 - y1) / (x2 - x1)`,
`addX x1 y1 x2 y2 = chordSlope^2 - x1 - x2`, and
`addY x1 y1 x2 y2 = chordSlope * (x1 - addX) - y1`.

Prove, for every `u ≠ 0` and `x1 ≠ x2`, that the affine chord-addition maps
`addX` and `addY` are equivariant under the scaling
`psi_u(x, y) = (u^2 * x, u^3 * y)`, with the expected weights `u^2` and `u^3`.

Zero `sorry`, zero custom axioms; only the standard Lean/Mathlib axioms.
-/

namespace ECDLP.R1075

variable {K : Type*} [Field K]

def chordSlope (x1 y1 x2 y2 : K) : K := (y2 - y1) / (x2 - x1)

def addX (x1 y1 x2 y2 : K) : K := chordSlope x1 y1 x2 y2 ^ 2 - x1 - x2

def addY (x1 y1 x2 y2 : K) : K :=
  chordSlope x1 y1 x2 y2 * (x1 - addX x1 y1 x2 y2) - y1

/-- The chord-addition slope scales by exactly `u` under `psi_u`. -/
theorem chordSlope_scale (u x1 y1 x2 y2 : K) (hu : u ≠ 0) (hx : x1 ≠ x2) :
    chordSlope (u ^ 2 * x1) (u ^ 3 * y1) (u ^ 2 * x2) (u ^ 3 * y2)
      = u * chordSlope x1 y1 x2 y2 := by
  unfold chordSlope
  have hden : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [hden, hu]

/-- `addX` is `psi_u`-equivariant with weight `u^2`. -/
theorem addX_scale (u x1 y1 x2 y2 : K) (hu : u ≠ 0) (hx : x1 ≠ x2) :
    addX (u ^ 2 * x1) (u ^ 3 * y1) (u ^ 2 * x2) (u ^ 3 * y2)
      = u ^ 2 * addX x1 y1 x2 y2 := by
  unfold addX
  rw [chordSlope_scale u x1 y1 x2 y2 hu hx]
  ring

/-- `addY` is `psi_u`-equivariant with weight `u^3`. -/
theorem addY_scale (u x1 y1 x2 y2 : K) (hu : u ≠ 0) (hx : x1 ≠ x2) :
    addY (u ^ 2 * x1) (u ^ 3 * y1) (u ^ 2 * x2) (u ^ 3 * y2)
      = u ^ 3 * addY x1 y1 x2 y2 := by
  unfold addY
  rw [chordSlope_scale u x1 y1 x2 y2 hu hx]
  rw [addX_scale u x1 y1 x2 y2 hu hx]
  ring

/-- Contract H3: strict affine chord-addition equivariance under `psi_u`. -/
theorem H3 (u x1 y1 x2 y2 : K) (hu : u ≠ 0) (hx : x1 ≠ x2) :
    addX (u ^ 2 * x1) (u ^ 3 * y1) (u ^ 2 * x2) (u ^ 3 * y2)
        = u ^ 2 * addX x1 y1 x2 y2 ∧
      addY (u ^ 2 * x1) (u ^ 3 * y1) (u ^ 2 * x2) (u ^ 3 * y2)
        = u ^ 3 * addY x1 y1 x2 y2 :=
  ⟨addX_scale u x1 y1 x2 y2 hu hx, addY_scale u x1 y1 x2 y2 hu hx⟩

end ECDLP.R1075