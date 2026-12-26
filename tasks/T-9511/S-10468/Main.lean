import Mathlib

/-!
# Montgomery-to-Weierstrass isomorphism, x-only Montgomery formulas, and Velu 2-isogeny

All statements are over an arbitrary field `F` (with the usual nondegeneracy
hypotheses `2 ≠ 0`, `3 ≠ 0`, and `B ≠ 0` where needed).  The proofs are
pure algebraic identities; there are no `sorry`s and no custom axioms.
-/

namespace ECDLP.Montgomery

variable {F : Type*} [Field F]

/-- The x-coordinate of the sum `P + Q` on the Montgomery curve
`B * v^2 = u^3 + A * u^2 + u`, using the chord slope. -/
def xAdd (A B u1 u2 v1 v2 : F) : F :=
  B * ((v2 - v1) / (u2 - u1))^2 - A - u1 - u2

/-- The x-coordinate of the difference `P - Q`, using the chord slope with `-Q`. -/
def xSub (A B u1 u2 v1 v2 : F) : F :=
  B * ((v2 + v1) / (u2 - u1))^2 - A - u1 - u2

/-- The x-coordinate of the doubling `2P`, using the tangent slope. -/
def xDouble (A B u v : F) : F :=
  B * (((3 * u^2 + 2 * A * u + 1) / (2 * B * v))^2) - A - 2 * u

/-- The explicit Velu 2-isogeny on `M_{A,1}` for `u ≠ 0`. -/
def phi2 (_A u v : F) : F × F :=
  (u + u⁻¹, v * (1 - (u^2)⁻¹))

/-- The Montgomery-to-short-Weierstrass map on coordinates. -/
def shortX (A B u : F) : F := (u + A / 3) / B

/-- The Montgomery-to-short-Weierstrass map on coordinates. -/
def shortY (B v : F) : F := v / B

/-- The short-Weierstrass `a`-coefficient corresponding to `M_{A,B}`. -/
def shortA (A B : F) : F := (3 - A^2) / (3 * B^2)

/-- The short-Weierstrass `b`-coefficient corresponding to `M_{A,B}`. -/
def shortB (A B : F) : F := (2 * A^3 - 9 * A) / (27 * B^3)

/-- Forward Montgomery-to-short-Weierstrass isomorphism. -/
theorem montgomery_to_weierstrass
    {A B u v x y : F}
    (_h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hB : B ≠ 0)
    (hcurve : B * v^2 = u^3 + A * u^2 + u)
    (hx : x = shortX A B u) (hy : y = shortY B v) :
    y^2 = x^3 + shortA A B * x + shortB A B := by
  subst x
  subst y
  unfold shortX shortY shortA shortB at *
  have h27 : (27 : F) ≠ 0 := by
    have h27eq : (27 : F) = (3 : F)^3 := by norm_num
    rw [h27eq]
    exact pow_ne_zero 3 h3
  field_simp [hB, h3, h27]
  rw [show v^2 * B = B * v^2 by ring, hcurve]
  ring

/-- Backward short-Weierstrass-to-Montgomery isomorphism. -/
theorem weierstrass_to_montgomery
    {A B u v x y : F}
    (_h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hB : B ≠ 0)
    (hshort : y^2 = x^3 + shortA A B * x + shortB A B)
    (hx : u = B * x - A / 3) (hy : v = B * y) :
    B * v^2 = u^3 + A * u^2 + u := by
  subst u
  subst v
  unfold shortA shortB at *
  have h27 : (27 : F) ≠ 0 := by
    have h27eq : (27 : F) = (3 : F)^3 := by norm_num
    rw [h27eq]
    exact pow_ne_zero 3 h3
  field_simp [hB, h3, h27]
  rw [hshort]
  field_simp [hB, h3, h27]
  ring

/-- The direct forward and backward maps are inverse to each other. -/
theorem montgomery_weierstrass_iff
    {A B u v x y : F}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hB : B ≠ 0)
    (hx : x = shortX A B u) (hy : y = shortY B v) :
    (B * v^2 = u^3 + A * u^2 + u) ↔
      (y^2 = x^3 + shortA A B * x + shortB A B) := by
  constructor
  · intro h
    exact montgomery_to_weierstrass h2 h3 hB h hx hy
  · intro h
    have hu' : u = B * x - A / 3 := by
      rw [hx]
      unfold shortX
      field_simp [hB]
      ring_nf
    have hv' : v = B * y := by
      rw [hy]
      unfold shortY
      field_simp [hB]
    exact weierstrass_to_montgomery h2 h3 hB h hu' hv'

/-- Explicit inverse on the `u`-coordinate. -/
theorem shortX_inv (A B u : F) (hB : B ≠ 0) :
    B * shortX A B u - A / 3 = u := by
  unfold shortX
  field_simp [hB]
  ring

/-- Explicit inverse on the `v`-coordinate. -/
theorem shortY_inv (B v : F) (hB : B ≠ 0) :
    B * shortY B v = v := by
  unfold shortY
  field_simp [hB]

/-- Montgomery doubling x-coordinate formula. -/
theorem montgomery_doubling_x
    {A B u v : F}
    (h2 : (2 : F) ≠ 0) (hB : B ≠ 0)
    (hcurve : B * v^2 = u^3 + A * u^2 + u)
    (hv : v ≠ 0) :
    xDouble A B u v = (u^2 - 1)^2 / (4 * u * (u^2 + A * u + 1)) := by
  have h4 : (4 : F) ≠ 0 := by
    have h4eq : (4 : F) = 2 * 2 := by norm_num
    rw [h4eq]
    exact mul_ne_zero h2 h2
  have hv2sq : v^2 = (u^3 + A * u^2 + u) / B := by
    rw [eq_div_iff hB]
    rw [mul_comm]
    exact hcurve
  have hu : u ≠ 0 := by
    intro hu0
    have hzero : B * v^2 = 0 := by
      rw [hcurve, hu0]
      ring
    have hv0 : v = 0 := by
      have : v^2 = 0 := (mul_eq_zero.mp hzero).resolve_left hB
      exact sq_eq_zero_iff.mp this
    exact hv hv0
  have hquad : u^2 + A * u + 1 ≠ 0 := by
    intro hq
    have hzero : B * v^2 = 0 := by
      calc
        B * v^2 = u * (u^2 + A * u + 1) := by
          rw [hcurve]
          ring
        _ = 0 := by rw [hq]; ring
    have hv0 : v = 0 := by
      have : v^2 = 0 := (mul_eq_zero.mp hzero).resolve_left hB
      exact sq_eq_zero_iff.mp this
    exact hv hv0
  have hquad' : 1 + u * A + u^2 ≠ 0 := by
    convert hquad using 1
    ring
  have hquad'' : u * (u + A) + 1 ≠ 0 := by
    convert hquad using 1
    ring
  have hden : 4 * u * (u^2 + A * u + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h4 hu) hquad
  rw [xDouble]
  field_simp [h2, hB, hv, hden]
  rw [hv2sq]
  field_simp [hquad'', hB]
  ring_nf

/-- Montgomery differential-addition product identity. -/
theorem montgomery_diff_add_product
    {A B u1 u2 v1 v2 : F}
    (hB : B ≠ 0)
    (h1 : B * v1^2 = u1^3 + A * u1^2 + u1)
    (h2c : B * v2^2 = u2^3 + A * u2^2 + u2)
    (hne : u1 ≠ u2) :
    xAdd A B u1 u2 v1 v2 * xSub A B u1 u2 v1 v2 =
      (u1 * u2 - 1)^2 / (u1 - u2)^2 := by
  have hv1sq : v1^2 = (u1^3 + A * u1^2 + u1) / B := by
    rw [eq_div_iff hB]
    rw [mul_comm]
    exact h1
  have hv2sq : v2^2 = (u2^3 + A * u2^2 + u2) / B := by
    rw [eq_div_iff hB]
    rw [mul_comm]
    exact h2c
  have hdiffq : ((v2 - v1) / (u2 - u1))^2 =
      (v2^2 - 2 * v1 * v2 + v1^2) / (u2 - u1)^2 := by
    field_simp [hne]
    ring
  have hsumq : ((v2 + v1) / (u2 - u1))^2 =
      (v2^2 + 2 * v1 * v2 + v1^2) / (u2 - u1)^2 := by
    field_simp [hne]
    ring
  rw [xAdd, xSub, hdiffq, hsumq]
  simp only [hv1sq, hv2sq]
  field_simp [hB, hne]
  ring_nf
  simp only [hv1sq, hv2sq]
  field_simp [hB]
  ring

/-- Soundness of the explicit Velu 2-isogeny on `M_{A,1}`: its image lies on
the target curve `v'^2 = (u' + A) * (u'^2 - 4)`. -/
theorem velu2_image
    {A u v : F}
    (hcurve : v^2 = u^3 + A * u^2 + u)
    (hu : u ≠ 0) :
    (phi2 A u v).2^2 =
      ((phi2 A u v).1 + A) * ((phi2 A u v).1^2 - 4) := by
  simp only [phi2]
  have hv2sq : v^2 = u^3 + A * u^2 + u := hcurve
  rw [show (v * (1 - (u^2)⁻¹))^2 =
      v^2 * (1 - (u^2)⁻¹)^2 by ring]
  rw [hv2sq]
  field_simp [hu]
  ring_nf

/-- The only affine point of `M_{A,1}` with `u = 0` is `(0, 0)`;
this is the non-identity point in the kernel of the Velu 2-isogeny. -/
theorem velu2_affine_u_zero
    {A u v : F}
    (hcurve : v^2 = u^3 + A * u^2 + u)
    (hu : u = 0) :
    v = 0 := by
  subst u
  simpa using hcurve

/-- Negation-equivariance of the Velu 2-isogeny: `phi2(-P) = -phi2(P)`. -/
theorem velu2_neg {A u v : F} :
    phi2 A u (-v) = (u + u⁻¹, -(v * (1 - (u^2)⁻¹))) := by
  ext <;> simp [phi2]

/-- Negation-equivariance in image-coordinate form. -/
theorem velu2_neg_image {A u v : F} :
    phi2 A u (-v) = (u + u⁻¹, -((phi2 A u v).2)) := by
  ext <;> simp [phi2]

end ECDLP.Montgomery
