import Mathlib.Tactic

/-!
# T-9755: Lean 4 Formalization of the `j = 1728` Vélu 2-Isogeny Pair `E_a ↔ E_{-4a}` and Exact `[2]`-Composition

Self-contained zero-sorry Lean 4 formalization over an arbitrary `{K : Type*} [Field K]`
of the explicit Vélu 2-isogeny `ι₂ : E_a → E_{-4a}` with kernel `{O, (0, 0)}`, its dual
`ι̂₂ : E_{-4a} → E_a`, and the exact `[2]`-multiplication composition `ι̂₂ ∘ ι₂ = [2]` on
both `x`- and `y`-coordinates (plus reverse composition `ι₂ ∘ ι̂₂ = [2]`, constructive
`CommRing` cofactor identities, negation and order-4 CM `[i]`-equivariance, and explicit
kernel-translation invariance under `T = (0, 0)`).
-/

namespace ECDLP.Velu2

/-- `j = 1728` short-Weierstrass curve predicate `E_a : y^2 = x^3 + a * x`. -/
def OnE1728 {K : Type*} [Field K] (a x y : K) : Prop :=
  y ^ 2 = x ^ 3 + a * x

/-- Forward Vélu 2-isogeny `x`-map `ι₂ : E_a → E_{-4a}`. -/
def iso2X {K : Type*} [Field K] (a x : K) : K :=
  x + a / x

/-- Forward Vélu 2-isogeny `y`-map `ι₂ : E_a → E_{-4a}`. -/
def iso2Y {K : Type*} [Field K] (a x y : K) : K :=
  y * (1 - a / x ^ 2)

/-- Dual Vélu 2-isogeny `x`-map `ι̂₂ : E_{-4a} → E_a`. -/
def dual2X {K : Type*} [Field K] (a u : K) : K :=
  u / 4 - a / u

/-- Dual Vélu 2-isogeny `y`-map `ι̂₂ : E_{-4a} → E_a`. -/
def dual2Y {K : Type*} [Field K] (a u v : K) : K :=
  (v / 8) * (1 + 4 * a / u ^ 2)

/-- Affine tangent doubling slope on `E_a : y^2 = x^3 + a * x`. -/
def dblSlope {K : Type*} [Field K] (a x y : K) : K :=
  (3 * x ^ 2 + a) / (2 * y)

/-- Affine tangent doubling `x`-coordinate on `E_a`. -/
def dblX {K : Type*} [Field K] (a x y : K) : K :=
  (dblSlope a x y) ^ 2 - 2 * x

/-- Affine tangent doubling `y`-coordinate on `E_a`. -/
def dblY {K : Type*} [Field K] (a x y : K) : K :=
  dblSlope a x y * (x - dblX a x y) - y

/-- Purely constructive `[CommRing R]` cleared-denominator identity for `ι₂ : E_a → E_{-4a}`. -/
theorem iso2_cleared_ring {R : Type*} [CommRing R] (a x y : R) :
    (x ^ 2 - a) ^ 2 * y ^ 2 - ((x ^ 2 + a) ^ 3 * x - 4 * a * (x ^ 2 + a) * x ^ 3) =
      (x ^ 2 - a) ^ 2 * (y ^ 2 - (x ^ 3 + a * x)) := by
  ring

/-- Purely constructive `[CommRing R]` cleared-denominator identity for `ι̂₂ : E_{-4a} → E_a`. -/
theorem dual2_cleared_ring {R : Type*} [CommRing R] (a u v : R) :
    (u ^ 2 + 4 * a) ^ 2 * v ^ 2 - ((u ^ 2 - 4 * a) ^ 3 * u + 16 * a * (u ^ 2 - 4 * a) * u ^ 3) =
      (u ^ 2 + 4 * a) ^ 2 * (v ^ 2 - (u ^ 3 + (-4 * a) * u)) := by
  ring

/-- **Required Theorem 1 (`iso2_on_curve`)**: Forward soundness of `ι₂ : E_a → E_{-4a}`
    over any `[Field K]` (all characteristics!). -/
theorem iso2_on_curve {K : Type*} [Field K] {a x y : K}
    (hon : OnE1728 a x y) (hx : x ≠ 0) :
    OnE1728 (-4 * a) (iso2X a x) (iso2Y a x y) := by
  unfold OnE1728 at hon ⊢
  unfold iso2X iso2Y
  field_simp [hx]
  linear_combination (x ^ 2 - a) ^ 2 * hon

/-- **Required Theorem 2 (`dual2_on_curve`)**: Dual soundness of `ι̂₂ : E_{-4a} → E_a`
    over any `[Field K]` with `(2 : K) ≠ 0`. -/
theorem dual2_on_curve {K : Type*} [Field K] {a u v : K}
    (h2 : (2 : K) ≠ 0) (hon : OnE1728 (-4 * a) u v) (hu : u ≠ 0) :
    OnE1728 a (dual2X a u) (dual2Y a u v) := by
  have h4 : (4 : K) ≠ 0 := by
    have hp : (4 : K) = (2 : K) ^ 2 := by norm_num
    rw [hp]
    exact pow_ne_zero 2 h2
  have h8 : (8 : K) ≠ 0 := by
    have hp : (8 : K) = (2 : K) ^ 3 := by norm_num
    rw [hp]
    exact pow_ne_zero 3 h2
  unfold OnE1728 at hon ⊢
  unfold dual2X dual2Y
  field_simp [h4, h8, hu]
  rw [hon]
  ring

/-- **Required Theorem 3 (`dual2_comp_iso2_x`)**: Exact `[2]`-composition on `x`-coordinates,
    `dual2X a (iso2X a x) = (x^2 - a)^2 / (4 * y^2)`. -/
theorem dual2_comp_iso2_x {K : Type*} [Field K] {a x y : K}
    (h2 : (2 : K) ≠ 0) (hon : OnE1728 a x y) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxa : x ^ 2 + a ≠ 0) :
    dual2X a (iso2X a x) = (x ^ 2 - a) ^ 2 / (4 * y ^ 2) := by
  have h4 : (4 : K) ≠ 0 := by
    have hp : (4 : K) = (2 : K) ^ 2 := by norm_num
    rw [hp]
    exact pow_ne_zero 2 h2
  have hu_eq : iso2X a x = (x ^ 2 + a) / x := by
    unfold iso2X
    field_simp [hx]
  have hu_ne : iso2X a x ≠ 0 := by
    rw [hu_eq]
    exact div_ne_zero hxa hx
  unfold OnE1728 at hon
  unfold dual2X
  rw [hu_eq]
  have hden : 4 * y ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 hy)
  field_simp [h4, hx, hy, hxa, hden]
  linear_combination (x ^ 2 - a) ^ 2 * hon

/-- Identification of the `[2]`-composition `x`-formula with affine tangent doubling `dblX a x y`. -/
theorem dual2_comp_iso2_eq_dblX {K : Type*} [Field K] {a x y : K}
    (h2 : (2 : K) ≠ 0) (hon : OnE1728 a x y) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxa : x ^ 2 + a ≠ 0) :
    dual2X a (iso2X a x) = dblX a x y := by
  rw [dual2_comp_iso2_x h2 hon hx hy hxa]
  unfold OnE1728 at hon
  unfold dblX dblSlope
  have h4 : (4 : K) ≠ 0 := by
    have hp : (4 : K) = (2 : K) ^ 2 := by norm_num
    rw [hp]
    exact pow_ne_zero 2 h2
  field_simp [h2, h4, hy]
  rw [hon]
  ring

/-- Exact `[2]`-composition on `y`-coordinates: `dual2Y a (iso2X a x) (iso2Y a x y) = dblY a x y`. -/
theorem dual2_comp_iso2_eq_dblY {K : Type*} [Field K] {a x y : K}
    (h2 : (2 : K) ≠ 0) (hon : OnE1728 a x y) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxa : x ^ 2 + a ≠ 0) :
    dual2Y a (iso2X a x) (iso2Y a x y) = dblY a x y := by
  have h4 : (4 : K) ≠ 0 := by
    have hp : (4 : K) = (2 : K) ^ 2 := by norm_num
    rw [hp]
    exact pow_ne_zero 2 h2
  have h8 : (8 : K) ≠ 0 := by
    have hp : (8 : K) = (2 : K) ^ 3 := by norm_num
    rw [hp]
    exact pow_ne_zero 3 h2
  have hu_eq : iso2X a x = (x ^ 2 + a) / x := by
    unfold iso2X
    field_simp [hx]
  unfold OnE1728 at hon
  have hy4 : y ^ 4 = (x ^ 3 + a * x) ^ 2 := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (x ^ 3 + a * x) ^ 2 := by rw [hon]
  unfold dual2Y iso2Y dblY dblX dblSlope
  rw [hu_eq]
  field_simp [h2, h4, h8, hx, hy, hxa]
  ring_nf
  rw [hy4, hon]
  ring

/-- Reverse composition `ι₂ ∘ ι̂₂ = [2]` on `x`-coordinates of `E_{-4a}`. -/
theorem iso2_comp_dual2_x {K : Type*} [Field K] {a u v : K}
    (h2 : (2 : K) ≠ 0) (hon : OnE1728 (-4 * a) u v) (hu : u ≠ 0) (hv : v ≠ 0)
    (hua : u ^ 2 - 4 * a ≠ 0) :
    iso2X a (dual2X a u) = (u ^ 2 + 4 * a) ^ 2 / (4 * v ^ 2) := by
  have h4 : (4 : K) ≠ 0 := by
    have hp : (4 : K) = (2 : K) ^ 2 := by norm_num
    rw [hp]
    exact pow_ne_zero 2 h2
  have hx_eq : dual2X a u = (u ^ 2 - 4 * a) / (4 * u) := by
    unfold dual2X
    field_simp [h4, hu]
  unfold OnE1728 at hon
  unfold iso2X
  rw [hx_eq]
  field_simp [h4, hu, hv, hua]
  rw [hon]
  ring

/-- Negation equivariance of both `ι₂` and `ι̂₂`. -/
theorem iso2_dual2_neg_equiv {K : Type*} [Field K] (a x y u v : K) :
    iso2Y a x (-y) = -(iso2Y a x y) ∧ dual2Y a u (-v) = -(dual2Y a u v) := by
  unfold iso2Y dual2Y
  exact ⟨by ring, by ring⟩

/-- Strict equivariance of `ι₂` and `ι̂₂` under the `j = 1728` CM automorphism `[i](x, y) = (-x, ζ * y)`. -/
theorem iso2_dual2_cm_equiv {K : Type*} [Field K] (a ζ x y u v : K) :
    iso2X a (-x) = -(iso2X a x) ∧
    iso2Y a (-x) (ζ * y) = ζ * iso2Y a x y ∧
    dual2X a (-u) = -(dual2X a u) ∧
    dual2Y a (-u) (ζ * v) = ζ * dual2Y a u v := by
  unfold iso2X iso2Y dual2X dual2Y
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_neg]; ring
  · have hx2 : (-x) ^ 2 = x ^ 2 := by ring
    rw [hx2]; ring
  · rw [neg_div, div_neg]; ring
  · have hu2 : (-u) ^ 2 = u ^ 2 := by ring
    rw [hu2]; ring

/-- Explicit kernel-translation invariance: adding `T = (0, 0) ∈ E_a[2]` sends
    `(x, y) ↦ (a / x, -a * y / x^2)`, which has the exact same `ι₂`-image! -/
theorem iso2_kernel_translation_invar {K : Type*} [Field K] {a x y : K}
    (ha : a ≠ 0) (hx : x ≠ 0) :
    iso2X a (a / x) = iso2X a x ∧
    iso2Y a (a / x) (-a * y / x ^ 2) = iso2Y a x y := by
  unfold iso2X iso2Y
  refine ⟨?_, ?_⟩
  · field_simp [ha, hx]; ring
  · field_simp [ha, hx]; ring

end ECDLP.Velu2
