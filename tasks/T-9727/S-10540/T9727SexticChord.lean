import Mathlib.Tactic

/-!
# T-9727 (Wave R983 Step 3): Exact Affine Chord-Addition Equivariance of `ψ_u : E_b → E_{u^6 b}`

In `namespace R983`, we define `OnE0`, `scaleX`, `scaleY`, `chordSlope`, `chordAddX`,
`chordAddY`, and `H3` matching the R983 reduction on `T-0104`, and prove
`theorem h3_proof {K : Type*} [Field K] : R983.H3 K` for an arbitrary `[Field K]`
(all characteristics), together with inverse homomorphism roundtrip, tangent doubling
equivariance, affine chord-addition curve soundness on `E_b` and `E_{u^6 b}`, and
purely constructive `CommRing` cleared-denominator scaling identities.
-/

namespace R983

/-- `j = 0` curve predicate `E_b : y^2 = x^3 + b`. -/
def OnE0 {R : Type*} [CommRing R] (b x y : R) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- Sextic scaling `x`-map `x ↦ u^2 * x`. -/
def scaleX {R : Type*} [CommRing R] (u x : R) : R :=
  u ^ 2 * x

/-- Sextic scaling `y`-map `y ↦ u^3 * y`. -/
def scaleY {R : Type*} [CommRing R] (u y : R) : R :=
  u ^ 3 * y

/-- Affine chord slope `(y2 - y1) / (x2 - x1)`. -/
def chordSlope {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  (y2 - y1) / (x2 - x1)

/-- Affine chord-addition `x`-coordinate `λ^2 - x1 - x2`. -/
def chordAddX {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  let lam := chordSlope x1 y1 x2 y2
  lam ^ 2 - x1 - x2

/-- Affine chord-addition `y`-coordinate `λ * (x1 - x3) - y1`. -/
def chordAddY {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  let lam := chordSlope x1 y1 x2 y2
  let x3 := chordAddX x1 y1 x2 y2
  lam * (x1 - x3) - y1

/-- Target contract `R983.H3`: exact affine chord-addition equivariance of `ψ_u`. -/
def H3 (K : Type*) [Field K] : Prop :=
  ∀ (u x1 y1 x2 y2 : K), u ≠ 0 → x1 ≠ x2 →
    chordAddX (scaleX u x1) (scaleY u y1) (scaleX u x2) (scaleY u y2) =
      scaleX u (chordAddX x1 y1 x2 y2) ∧
    chordAddY (scaleX u x1) (scaleY u y1) (scaleX u x2) (scaleY u y2) =
      scaleY u (chordAddY x1 y1 x2 y2)

/-- Tangent doubling slope on `E_b : y^2 = x^3 + b` (`a = 0`). -/
def dblSlope {K : Type*} [Field K] (x y : K) : K :=
  (3 * x ^ 2) / (2 * y)

/-- Tangent doubling `x`-coordinate `λ^2 - 2*x`. -/
def dblX {K : Type*} [Field K] (x y : K) : K :=
  let lam := dblSlope x y
  lam ^ 2 - 2 * x

/-- Tangent doubling `y`-coordinate `λ * (x - x3) - y`. -/
def dblY {K : Type*} [Field K] (x y : K) : K :=
  let lam := dblSlope x y
  let x3 := dblX x y
  lam * (x - x3) - y

/-- Distinct `x`-coordinates remain distinct under `scaleX u` when `u ≠ 0`. -/
theorem scaleX_ne {K : Type*} [Field K] {u x1 x2 : K} (hu : u ≠ 0) (hx : x1 ≠ x2) :
    scaleX u x1 ≠ scaleX u x2 := by
  intro heq
  unfold scaleX at heq
  exact hx (mul_left_cancel₀ (pow_ne_zero 2 hu) heq)

/-- Exact chord-slope scaling `λ(ψ_u P, ψ_u Q) = u * λ(P, Q)`. -/
theorem chordSlope_scale {K : Type*} [Field K] {u x1 y1 x2 y2 : K}
    (hu : u ≠ 0) (hx : x1 ≠ x2) :
    chordSlope (scaleX u x1) (scaleY u y1) (scaleX u x2) (scaleY u y2) =
      u * chordSlope x1 y1 x2 y2 := by
  have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hdu : scaleX u x2 - scaleX u x1 ≠ 0 := by
    unfold scaleX
    have hfac : u ^ 2 * x2 - u ^ 2 * x1 = u ^ 2 * (x2 - x1) := by ring
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 2 hu) hdx
  unfold chordSlope scaleX scaleY at *
  rw [div_eq_iff hdu]
  have hmul : u * ((y2 - y1) / (x2 - x1)) * (u ^ 2 * x2 - u ^ 2 * x1) =
      u ^ 3 * (x2 - x1) * ((y2 - y1) / (x2 - x1)) := by ring
  rw [hmul, mul_assoc, mul_div_cancel₀ _ hdx]
  ring

/-- `x`-coordinate chord-addition equivariance of `ψ_u`. -/
theorem chordAddX_scale {K : Type*} [Field K] {u x1 y1 x2 y2 : K}
    (hu : u ≠ 0) (hx : x1 ≠ x2) :
    chordAddX (scaleX u x1) (scaleY u y1) (scaleX u x2) (scaleY u y2) =
      scaleX u (chordAddX x1 y1 x2 y2) := by
  have hsl := chordSlope_scale (y1 := y1) (y2 := y2) hu hx
  unfold chordAddX
  rw [hsl]
  unfold scaleX
  ring

/-- `y`-coordinate chord-addition equivariance of `ψ_u`. -/
theorem chordAddY_scale {K : Type*} [Field K] {u x1 y1 x2 y2 : K}
    (hu : u ≠ 0) (hx : x1 ≠ x2) :
    chordAddY (scaleX u x1) (scaleY u y1) (scaleX u x2) (scaleY u y2) =
      scaleY u (chordAddY x1 y1 x2 y2) := by
  have hsl := chordSlope_scale (y1 := y1) (y2 := y2) hu hx
  have hx3 := chordAddX_scale (y1 := y1) (y2 := y2) hu hx
  unfold chordAddY
  rw [hsl, hx3]
  unfold scaleX scaleY
  ring

/-- Exact R983 Step 3 target theorem over any `[Field K]` (all characteristics). -/
theorem h3_proof {K : Type*} [Field K] : R983.H3 K := by
  intro u x1 y1 x2 y2 hu hx
  exact ⟨chordAddX_scale hu hx, chordAddY_scale hu hx⟩

/-- Inverse homomorphism roundtrip `ψ_{u⁻¹}(ψ_u(P) + ψ_u(Q)) = P + Q`. -/
theorem chordAdd_inv_roundtrip {K : Type*} [Field K] {u x1 y1 x2 y2 : K}
    (hu : u ≠ 0) (hx : x1 ≠ x2) :
    scaleX u⁻¹ (chordAddX (scaleX u x1) (scaleY u y1) (scaleX u x2) (scaleY u y2)) =
      chordAddX x1 y1 x2 y2 ∧
    scaleY u⁻¹ (chordAddY (scaleX u x1) (scaleY u y1) (scaleX u x2) (scaleY u y2)) =
      chordAddY x1 y1 x2 y2 := by
  rw [chordAddX_scale hu hx, chordAddY_scale hu hx]
  unfold scaleX scaleY
  exact ⟨by field_simp [hu], by field_simp [hu]⟩

/-- Exact tangent-doubling slope scaling `λ_dbl(ψ_u P) = u * λ_dbl(P)`. -/
theorem dblSlope_scale {K : Type*} [Field K] {u x y : K}
    (hu : u ≠ 0) (h2y : 2 * y ≠ 0) :
    dblSlope (scaleX u x) (scaleY u y) = u * dblSlope x y := by
  have h2yu : 2 * scaleY u y ≠ 0 := by
    unfold scaleY
    have hfac : 2 * (u ^ 3 * y) = u ^ 3 * (2 * y) := by ring
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 3 hu) h2y
  unfold dblSlope scaleX scaleY at *
  rw [div_eq_iff h2yu]
  have hmul : u * (3 * x ^ 2 / (2 * y)) * (2 * (u ^ 3 * y)) =
      u ^ 4 * (2 * y) * (3 * x ^ 2 / (2 * y)) := by ring
  rw [hmul, mul_assoc, mul_div_cancel₀ _ h2y]
  ring

/-- Exact tangent-doubling equivariance `2 · ψ_u(P) = ψ_u(2 · P)`. -/
theorem dbl_scale {K : Type*} [Field K] {u x y : K}
    (hu : u ≠ 0) (h2y : 2 * y ≠ 0) :
    dblX (scaleX u x) (scaleY u y) = scaleX u (dblX x y) ∧
    dblY (scaleX u x) (scaleY u y) = scaleY u (dblY x y) := by
  have hsl := dblSlope_scale (x := x) hu h2y
  have hx3 : dblX (scaleX u x) (scaleY u y) = scaleX u (dblX x y) := by
    unfold dblX
    rw [hsl]
    unfold scaleX
    ring
  refine ⟨hx3, ?_⟩
  unfold dblY
  rw [hsl, hx3]
  unfold scaleX scaleY
  ring

/-- Affine chord addition preserves `E_b : y^2 = x^3 + b` over any `[Field K]`. -/
theorem chordAdd_onE0 {K : Type*} [Field K] {b x1 y1 x2 y2 : K}
    (h1 : OnE0 b x1 y1) (h2 : OnE0 b x2 y2) (hx : x1 ≠ x2) :
    OnE0 b (chordAddX x1 y1 x2 y2) (chordAddY x1 y1 x2 y2) := by
  have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  set lam := chordSlope x1 y1 x2 y2
  have hlam : lam * (x2 - x1) = y2 - y1 := by
    dsimp [lam, chordSlope]
    exact div_mul_cancel₀ (y2 - y1) hdx
  have hsec_mul : (x2 - x1) * ((x2 ^ 2 + x1 * x2 + x1 ^ 2) - (2 * lam * y1 + lam ^ 2 * (x2 - x1))) = 0 := by
    unfold OnE0 at h1 h2
    linear_combination h1 - h2 - (y2 + y1 + lam * (x2 - x1)) * hlam
  have hsec : (x2 ^ 2 + x1 * x2 + x1 ^ 2) - (2 * lam * y1 + lam ^ 2 * (x2 - x1)) = 0 :=
    (mul_eq_zero.mp hsec_mul).resolve_left hdx
  unfold OnE0 chordAddY chordAddX at *
  change (lam * (x1 - (lam ^ 2 - x1 - x2)) - y1) ^ 2 = (lam ^ 2 - x1 - x2) ^ 3 + b
  linear_combination h1 + (2 * x1 + x2 - lam ^ 2) * hsec

/-- Scaled chord addition lies on `E_{u^6 b}` for any `u ≠ 0`, `x1 ≠ x2`. -/
theorem chordAdd_scale_onE0 {K : Type*} [Field K] {b u x1 y1 x2 y2 : K}
    (hu : u ≠ 0) (hx : x1 ≠ x2) (h1 : OnE0 b x1 y1) (h2 : OnE0 b x2 y2) :
    OnE0 (u ^ 6 * b)
      (chordAddX (scaleX u x1) (scaleY u y1) (scaleX u x2) (scaleY u y2))
      (chordAddY (scaleX u x1) (scaleY u y1) (scaleX u x2) (scaleY u y2)) := by
  rw [chordAddX_scale hu hx, chordAddY_scale hu hx]
  have hsum := chordAdd_onE0 h1 h2 hx
  unfold OnE0 scaleX scaleY at *
  linear_combination u ^ 6 * hsum

/-- Purely constructive `[CommRing R]` cleared-denominator chord-addition scaling identities. -/
theorem chordAdd_cleared_ring {R : Type*} [CommRing R] (u x1 y1 x2 y2 : R) :
    ((scaleY u y2 - scaleY u y1) ^ 2 -
      (scaleX u x1 + scaleX u x2) * (scaleX u x2 - scaleX u x1) ^ 2) =
      u ^ 6 * ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) ∧
    ((scaleY u y2 - scaleY u y1) *
      (scaleX u x1 * (scaleX u x2 - scaleX u x1) ^ 2 -
        ((scaleY u y2 - scaleY u y1) ^ 2 -
          (scaleX u x1 + scaleX u x2) * (scaleX u x2 - scaleX u x1) ^ 2)) -
      scaleY u y1 * (scaleX u x2 - scaleX u x1) ^ 3) =
      u ^ 9 * ((y2 - y1) *
        (x1 * (x2 - x1) ^ 2 - ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2)) -
        y1 * (x2 - x1) ^ 3) := by
  unfold scaleX scaleY
  exact ⟨by ring, by ring⟩

end R983
