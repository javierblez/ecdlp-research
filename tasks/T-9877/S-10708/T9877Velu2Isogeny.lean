import Mathlib.Tactic

/-!
# T-9877: Degree-2 Velu Isogeny on 2-Torsion Curves `y^2 = x(x^2 + A x + B)`

Self-contained Lean 4 formalization over an arbitrary field `K` (`[Field K]`) of the
degree-2 Velu isogeny `phi : E_{A,B} -> E_{-2A, A^2 - 4B}` with kernel `{(0, 0), O}`:
1. Curve soundness: `(phiX A B x, phiY A B x y)` lies on `E_{-2A, A^2 - 4B}`;
2. Negation-equivariance: `phiY A B x (-y) = -phiY A B x y`;
3. 2-torsion translation `T = (0, 0)`: curve soundness, involution, and exact kernel
   invariance `phi(P + T) = phi(P)`;
4. Dual 2-isogeny composition `phi_hat o phi = [2]`: applying `phi_{-2A, A^2 - 4B}` to
   `phi_{A,B}(x, y)` and rescaling by `(1/4, 1/8)` equals exact affine tangent-line
   doubling `[2](x, y)` on `E_{A,B}` for `(2 : K) != 0`;
5. Discriminant relation `disc(-2A, A^2 - 4B) = 256 * B * (A^2 - 4B)^2` and exact
   nonsingularity equivalence `disc(-2A, A^2 - 4B) != 0 <-> disc A B != 0`.
-/

namespace ECDLP.Velu2

/-- Affine 2-torsion curve model `E_{A,B} : y^2 = x^3 + A * x^2 + B * x`. -/
def OnCurve {K : Type*} [Field K] (A B x y : K) : Prop :=
  y ^ 2 = x ^ 3 + A * x ^ 2 + B * x

/-- Discriminant `Delta(E_{A,B}) = 16 * B^2 * (A^2 - 4 * B)`. -/
def disc {K : Type*} [Field K] (A B : K) : K :=
  16 * B ^ 2 * (A ^ 2 - 4 * B)

/-- `x`-coordinate of the degree-2 Velu isogeny `phi_{A,B}` with kernel `{(0, 0), O}`. -/
def phiX {K : Type*} [Field K] (A B x : K) : K :=
  (x ^ 2 + A * x + B) / x

/-- `y`-coordinate of the degree-2 Velu isogeny `phi_{A,B}`. -/
def phiY {K : Type*} [Field K] (_A B x y : K) : K :=
  y * (x ^ 2 - B) / x ^ 2

/-- `x`-coordinate of translation by the 2-torsion point `T = (0, 0)`. -/
def shiftX {K : Type*} [Field K] (B x : K) : K :=
  B / x

/-- `y`-coordinate of translation by the 2-torsion point `T = (0, 0)`. -/
def shiftY {K : Type*} [Field K] (B x y : K) : K :=
  -(B * y) / x ^ 2

/-- Affine tangent slope for doubling on `E_{A,B} : y^2 = x^3 + A * x^2 + B * x`. -/
def dblSlope {K : Type*} [Field K] (A B x y : K) : K :=
  (3 * x ^ 2 + 2 * A * x + B) / (2 * y)

/-- Affine doubling `x`-coordinate on `E_{A,B}`. -/
def dblX {K : Type*} [Field K] (A B x y : K) : K :=
  (dblSlope A B x y) ^ 2 - A - 2 * x

/-- Affine doubling `y`-coordinate on `E_{A,B}`. -/
def dblY {K : Type*} [Field K] (A B x y : K) : K :=
  dblSlope A B x y * (x - dblX A B x y) - y

/-- 1. Curve soundness of the degree-2 Velu isogeny `phi : E_{A,B} -> E_{-2A, A^2 - 4B}`. -/
theorem phi_sound {K : Type*} [Field K] (A B x y : K)
    (hOn : OnCurve A B x y) (hx : x ≠ 0) :
    OnCurve (-2 * A) (A ^ 2 - 4 * B) (phiX A B x) (phiY A B x y) := by
  unfold OnCurve phiX phiY at *
  field_simp [hx]
  rw [hOn]
  ring

/-- 2. Negation-equivariance of `phi_{A,B}`. -/
theorem phi_neg {K : Type*} [Field K] (A B x y : K) :
    phiY A B x (-y) = -phiY A B x y := by
  unfold phiY
  ring

/-- 3a. Curve soundness of translation by the 2-torsion point `T = (0, 0)`. -/
theorem shift_sound {K : Type*} [Field K] (A B x y : K)
    (hOn : OnCurve A B x y) (hx : x ≠ 0) :
    OnCurve A B (shiftX B x) (shiftY B x y) := by
  unfold OnCurve shiftX shiftY at *
  field_simp [hx]
  rw [hOn]
  ring

/-- 3b. `shiftX` is an involution for `x != 0` and `B != 0`. -/
theorem shiftX_involution {K : Type*} [Field K] (B x : K)
    (hx : x ≠ 0) (hB : B ≠ 0) :
    shiftX B (shiftX B x) = x := by
  unfold shiftX
  field_simp [hx, hB]

/-- 3c. `shiftY` is an involution for `x != 0` and `B != 0`. -/
theorem shiftY_involution {K : Type*} [Field K] (B x y : K)
    (hx : x ≠ 0) (hB : B ≠ 0) :
    shiftY B (shiftX B x) (shiftY B x y) = y := by
  unfold shiftX shiftY
  field_simp [hx, hB]

/-- 3d. Kernel invariance of `phiX` under translation by `T = (0, 0)`. -/
theorem phiX_shift {K : Type*} [Field K] (A B x : K)
    (hx : x ≠ 0) (hB : B ≠ 0) :
    phiX A B (shiftX B x) = phiX A B x := by
  unfold phiX shiftX
  field_simp [hx, hB]
  ring

/-- 3e. Kernel invariance of `phiY` under translation by `T = (0, 0)`. -/
theorem phiY_shift {K : Type*} [Field K] (A B x y : K)
    (hx : x ≠ 0) (hB : B ≠ 0) :
    phiY A B (shiftX B x) (shiftY B x y) = phiY A B x y := by
  unfold phiY shiftX shiftY
  field_simp [hx, hB]
  ring

/-- Helper: on `E_{A,B}`, `phiX A B x = y^2 / x^2` for `x != 0`. -/
theorem phiX_eq_sq_div {K : Type*} [Field K] (A B x y : K)
    (hOn : OnCurve A B x y) (hx : x ≠ 0) :
    phiX A B x = y ^ 2 / x ^ 2 := by
  unfold OnCurve at hOn
  unfold phiX
  field_simp [hx]
  linear_combination -hOn

/-- 4a. Non-vanishing of `phiX A B x` for non-2-torsion curve points (`x != 0`, `y != 0`). -/
theorem phiX_ne_zero {K : Type*} [Field K] (A B x y : K)
    (hOn : OnCurve A B x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    phiX A B x ≠ 0 := by
  rw [phiX_eq_sq_div A B x y hOn hx]
  exact div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)

/-- Closed form of affine doubling `x`-coordinate on `E_{A,B}`: `dblX = (x^2 - B)^2 / (4 * y^2)`. -/
theorem dblX_closed {K : Type*} [Field K] (A B x y : K)
    (h2 : (2 : K) ≠ 0) (hOn : OnCurve A B x y) (hy : y ≠ 0) :
    dblX A B x y = (x ^ 2 - B) ^ 2 / (4 * y ^ 2) := by
  unfold OnCurve at hOn
  unfold dblX dblSlope
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 ^ 2 := by norm_num
    rw [this]
    exact pow_ne_zero 2 h2
  field_simp [h2, h4, hy]
  rw [hOn]
  ring

/-- Closed form of affine doubling `y`-coordinate on `E_{A,B}`. -/
theorem dblY_closed {K : Type*} [Field K] (A B x y : K)
    (h2 : (2 : K) ≠ 0) (hOn : OnCurve A B x y) (hy : y ≠ 0) :
    dblY A B x y =
      (x ^ 2 - B) * (x ^ 4 + 2 * A * x ^ 3 + 6 * B * x ^ 2 + 2 * A * B * x + B ^ 2) /
        (8 * y ^ 3) := by
  unfold dblY
  rw [dblX_closed A B x y h2 hOn hy]
  unfold dblSlope
  unfold OnCurve at hOn
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 ^ 2 := by norm_num
    rw [this]
    exact pow_ne_zero 2 h2
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 h2
  field_simp [h2, h4, h8, hy]
  have hy4 : y ^ 4 = (x ^ 3 + A * x ^ 2 + B * x) ^ 2 := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (x ^ 3 + A * x ^ 2 + B * x) ^ 2 := by rw [hOn]
  rw [hy4, hOn]
  ring

/-- 4b. Dual 2-isogeny composition `x`-coordinate:
`phiX (-2A) (A^2 - 4B) (phiX A B x) / 4 = dblX A B x y`. -/
theorem dual_comp_x {K : Type*} [Field K] (A B x y : K)
    (h2 : (2 : K) ≠ 0) (hOn : OnCurve A B x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    phiX (-2 * A) (A ^ 2 - 4 * B) (phiX A B x) / 4 = dblX A B x y := by
  rw [dblX_closed A B x y h2 hOn hy]
  have hnum : (phiX A B x) ^ 2 + (-2 * A) * (phiX A B x) + (A ^ 2 - 4 * B) =
      (x ^ 2 - B) ^ 2 / x ^ 2 := by
    unfold phiX
    field_simp [hx]
    ring
  change ((phiX A B x) ^ 2 + (-2 * A) * (phiX A B x) + (A ^ 2 - 4 * B)) /
      (phiX A B x) / 4 = (x ^ 2 - B) ^ 2 / (4 * y ^ 2)
  rw [hnum, phiX_eq_sq_div A B x y hOn hx]
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 ^ 2 := by norm_num
    rw [this]
    exact pow_ne_zero 2 h2
  field_simp [h4, hx, hy]

/-- 4c. Dual 2-isogeny composition `y`-coordinate:
`phiY (-2A) (A^2 - 4B) (phiX A B x) (phiY A B x y) / 8 = dblY A B x y`. -/
theorem dual_comp_y {K : Type*} [Field K] (A B x y : K)
    (h2 : (2 : K) ≠ 0) (hOn : OnCurve A B x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    phiY (-2 * A) (A ^ 2 - 4 * B) (phiX A B x) (phiY A B x y) / 8 = dblY A B x y := by
  rw [dblY_closed A B x y h2 hOn hy]
  have hnum : (phiX A B x) ^ 2 - (A ^ 2 - 4 * B) =
      (x ^ 4 + 2 * A * x ^ 3 + 6 * B * x ^ 2 + 2 * A * B * x + B ^ 2) / x ^ 2 := by
    unfold phiX
    field_simp [hx]
    ring
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 h2
  change phiY A B x y * ((phiX A B x) ^ 2 - (A ^ 2 - 4 * B)) / (phiX A B x) ^ 2 / 8 = _
  rw [hnum, phiX_eq_sq_div A B x y hOn hx]
  unfold phiY
  field_simp [h8, hx, hy]

/-- 5a. Exact discriminant relation under degree-2 Velu isogeny:
`disc (-2 * A) (A^2 - 4 * B) = 256 * B * (A^2 - 4 * B)^2`. -/
theorem disc_dual {K : Type*} [Field K] (A B : K) :
    disc (-2 * A) (A ^ 2 - 4 * B) = 256 * B * (A ^ 2 - 4 * B) ^ 2 := by
  unfold disc
  ring

/-- 5b. Nonsingularity preservation under degree-2 Velu isogeny for `(2 : K) != 0`:
`disc (-2 * A) (A^2 - 4 * B) != 0 <-> disc A B != 0`. -/
theorem disc_dual_ne_zero_iff {K : Type*} [Field K] (A B : K) (h2 : (2 : K) ≠ 0) :
    disc (-2 * A) (A ^ 2 - 4 * B) ≠ 0 ↔ disc A B ≠ 0 := by
  rw [disc_dual]
  unfold disc
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = 2 ^ 4 := by norm_num
    rw [this]
    exact pow_ne_zero 4 h2
  have h256 : (256 : K) ≠ 0 := by
    have : (256 : K) = 2 ^ 8 := by norm_num
    rw [this]
    exact pow_ne_zero 8 h2
  constructor
  · intro h
    have hB : B ≠ 0 := by
      intro hb
      apply h
      rw [hb]
      ring
    have hD : A ^ 2 - 4 * B ≠ 0 := by
      intro hd
      apply h
      rw [hd]
      ring
    exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 hB)) hD
  · intro h
    have hB : B ≠ 0 := by
      intro hb
      apply h
      rw [hb]
      ring
    have hD : A ^ 2 - 4 * B ≠ 0 := by
      intro hd
      apply h
      rw [hd]
      ring
    exact mul_ne_zero (mul_ne_zero h256 hB) (pow_ne_zero 2 hD)

end ECDLP.Velu2
