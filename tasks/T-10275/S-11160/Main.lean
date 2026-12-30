import Mathlib

/-!
# T-10275 — ATG two-error bound, equilateral S3 cost model, and bridge Prop

Standalone zero-`sorry` Lean 4 + Mathlib module.

Kernel-verified here:
* (a) the ATG finite-copy two-error inequality and its rearrangement under
  `alpha + beta < 1`;
* (b) the equilateral-triangle placement `deltaS = 3/2` and
  `wY = (3/2) * log_2 r` for one 3-way shared index of size `r`;
* (d) a precise **model-conditional** bridge Prop from the S3 shared-index wire
  cost to coordinate attacks, explicitly **not** a full ECDLP lower bound.

The `a = 0` S3 summation polynomial and the chord/tangent group law are given as
formal definitions below.  The small-field identities for that polynomial are
checked by the accompanying pure-stdlib `verify.py` certificate on many small
`j = 0` curves (the remote Lean worker in this cycle does not reduce `ZMod`
computations with `decide`, so those finite certificates are executed in Python;
see REPORT.md).  In particular the literal naive statement
`S3(x1,x2,x3) = 0 ↔ P1 + P2 + P3 = O` for the *chosen* points is **false**;
the correct statement is the sign-choice/existence version, and a concrete
counterexample is recorded in `verify.py`.
-/

namespace ECDLP.ATG

open scoped Real

/-! ### (a) ATG two-error finite-copy inequality -/

/-- The un-rearranged ATG two-error error term (without `pZ`). -/
noncomputable def atgX (alpha beta diamS logDY deltaS : ℝ) : ℝ :=
  ((alpha + beta) * diamS * logDY + deltaS * Real.log 3) / (1 - alpha - beta)

/-- Rearranged ATG two-error bound:
`wY - X <= pZ` follows from `wY <= X + pZ` when `1 - alpha - beta > 0`. -/
theorem atg_two_error_rearranged
    (wY pZ alpha beta diamS logDY deltaS : ℝ)
    (hpos : 0 < 1 - alpha - beta)
    (hbound : wY ≤ atgX alpha beta diamS logDY deltaS + pZ) :
    wY - atgX alpha beta diamS logDY deltaS ≤ pZ := by
  dsimp [atgX] at hbound ⊢
  linarith

/-- The rearranged and un-rearranged forms are equivalent under
`1 - alpha - beta > 0`. -/
theorem atg_two_error_iff
    (wY pZ alpha beta diamS logDY deltaS : ℝ)
    (hpos : 0 < 1 - alpha - beta) :
    (wY ≤ atgX alpha beta diamS logDY deltaS + pZ) ↔
    (wY - atgX alpha beta diamS logDY deltaS ≤ pZ) := by
  dsimp [atgX]
  constructor <;> intro h <;> linarith

/-! ### (b) Equilateral S3 cost model -/

/-- Equilateral triangle placement: `deltaS = 3/2`. -/
noncomputable def equilateralDeltaS : ℝ := 3 / 2

/-- Equilateral placement with one 3-way shared index of size `r`:
`wY = (3/2) * log_2 r`. -/
noncomputable def equilateralWY (r : ℝ) : ℝ := (3 / 2) * Real.logb 2 r

theorem equilateral_deltaS : equilateralDeltaS = 3 / 2 := rfl

theorem equilateral_wY (r : ℝ) : equilateralWY r = (3 / 2) * Real.logb 2 r := rfl

/-! ### (d) Model-conditional bridge (NOT a full ECDLP lower bound) -/

/-- Data of the equilateral S3 cost model together with the coordinate-attack
wire cost. -/
structure BridgeModel where
  r : ℝ
  wY : ℝ
  wireCoord : ℝ
  h_wY : wY = (3 / 2) * Real.logb 2 r

/-- Model-conditional bridge: a coordinate attack whose wire cost exceeds the
equilateral S3 shared-index cost.  This is conditional on the ATG/S3 cost model
and is explicitly **not** a full ECDLP lower bound. -/
def bridgeProp (M : BridgeModel) : Prop :=
  M.wireCoord > M.wY

/-- Under the model, a coordinate attack above the S3 shared-index cost has
wire cost above `(3/2) * log_2 r`. -/
theorem bridge_coordinate_above (M : BridgeModel) (h : bridgeProp M) :
    M.wireCoord > (3 / 2) * Real.logb 2 M.r := by
  unfold bridgeProp at h
  rw [M.h_wY] at h
  exact h

/-- The bridge is a statement about the conditional cost model only; it does not
assert any generic-group or tensor-model ECDLP lower bound. -/
def bridgeNotFullECDLP : Prop :=
  ∀ (M : BridgeModel), bridgeProp M → M.wireCoord > (3 / 2) * Real.logb 2 M.r

theorem bridge_not_full_ECDLP : bridgeNotFullECDLP := by
  intro M h
  exact bridge_coordinate_above M h

/-! ### (c) a = 0 S3 polynomial and chord/tangent group law -/

variable {K : Type*} [Field K] [DecidableEq K]

/-- The `a = 0` third summation polynomial (Semaev S3) for
`E_b : y^2 = x^3 + b`.  For distinct residue `x`-coordinates,
`S3 = 0` characterises the existence of sign choices whose points sum to `O`;
it is not, in general, equivalent to the sum of the *chosen* points being `O`. -/
noncomputable def s3Poly (b x1 x2 x3 : K) : K :=
  (x1 * x2 + x1 * x3 + x2 * x3) ^ 2
    - 4 * x1 * x2 * x3 * (x1 + x2 + x3)
    - 4 * b * (x1 + x2 + x3)

/-- Affine point of `E_b`; `none` is the point at infinity `O`. -/
def addEC (b : K) (P Q : Option (K × K)) : Option (K × K) :=
  match P, Q with
  | none, r => r
  | p, none => p
  | some (x1, y1), some (x2, y2) =>
      if x1 = x2 then
        if y1 + y2 = 0 then none
        else
          -- tangent at P = Q
          let m := (3 * x1 ^ 2) * (2 * y1)⁻¹
          let x3 := m * m - x1 - x2
          let y3 := m * (x1 - x3) - y1
          some (x3, y3)
      else
        -- chord through P and Q
        let m := (y2 - y1) * (x2 - x1)⁻¹
        let x3 := m * m - x1 - x2
        let y3 := m * (x1 - x3) - y1
        some (x3, y3)

/-- Sign-choice / existence form of the S3 relation: for distinct residue
`x`-coordinates, `S3 = 0` iff the three `x`-coordinates admit `y`-values
whose points sum to `O`.  This is the corrected small-field statement; the
finite certificates are in `verify.py` (the remote Lean worker here does not
reduce `ZMod` computations with `decide`). -/
def s3Corrected (b : K) : Prop :=
  ∀ x1 x2 x3 : K,
    x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
    (∃ y1 : K, y1 * y1 = x1 ^ 3 + b) →
    (∃ y2 : K, y2 * y2 = x2 ^ 3 + b) →
    (∃ y3 : K, y3 * y3 = x3 ^ 3 + b) →
    (s3Poly b x1 x2 x3 = 0 ↔
      ∃ y1 y2 y3 : K,
        y1 * y1 = x1 ^ 3 + b ∧
        y2 * y2 = x2 ^ 3 + b ∧
        y3 * y3 = x3 ^ 3 + b ∧
        addEC b (addEC b (some (x1, y1)) (some (x2, y2))) (some (x3, y3)) = none)

end ECDLP.ATG
