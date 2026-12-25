import Mathlib.Tactic

/-!
# T-9460 (`ECDLP.R971J0.H1`): `j = 0` Sextic Scaling Isomorphism `E_b ↔ E_{u^6 b}`

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R971J0` (Wave R971 on `T-0104`):
1. Unconditional `[CommRing R]` forward scaling `(u^3 * y)^2 = (u^2 * x)^3 + u^6 * b`.
2. Exact reduction contract `ECDLP.R971J0.H1` over any `[Field F]` with `u ≠ 0`.
3. Inverse soundness & exact two-sided bijection, discriminant weight-12 scaling,
   negation & CM `φ`-equivariance, chord-addition and tangent-doubling group-homomorphism
   preservation, `u^6 = 1` automorphism closure, and multiplicative group action.
-/

namespace ECDLP.R971J0

/-- Unconditional `[CommRing R]` forward sextic scaling map `(x, y) ↦ (u^2 * x, u^3 * y)`
sending `E_b : y^2 = x^3 + b` to `E_{u^6 * b}`. -/
theorem sextic_fwd_commRing {R : Type*} [CommRing R] (b u x y : R)
    (h : y ^ 2 = x ^ 3 + b) :
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + u ^ 6 * b := by
  calc
    (u ^ 3 * y) ^ 2 = u ^ 6 * y ^ 2 := by ring
    _ = u ^ 6 * (x ^ 3 + b) := by rw [h]
    _ = (u ^ 2 * x) ^ 3 + u ^ 6 * b := by ring

/-- Exact reduction contract `ECDLP.R971J0.H1`: over any `[Field F]`, given `u ≠ 0`
and `y^2 = x^3 + b`, both `(u^3 * y)^2 = (u^2 * x)^3 + u^6 * b` and the inverse
projection satisfies `((u^3 * y) / u^3)^2 = ((u^2 * x) / u^2)^3 + b`. -/
theorem H1 {F : Type*} [Field F] (b u x y : F)
    (hu : u ≠ 0) (h : y ^ 2 = x ^ 3 + b) :
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + u ^ 6 * b ∧
    ((u ^ 3 * y) / u ^ 3) ^ 2 = ((u ^ 2 * x) / u ^ 2) ^ 3 + b := by
  refine ⟨sextic_fwd_commRing b u x y h, ?_⟩
  rw [mul_div_cancel_left₀ y (pow_ne_zero 3 hu), mul_div_cancel_left₀ x (pow_ne_zero 2 hu)]
  exact h

/-- Inverse sextic scaling soundness: `(X, Y) ↦ (X / u^2, Y / u^3)` maps `E_{u^6 * b}`
back to `E_b` for any `u ≠ 0`. -/
theorem sextic_inv_soundness {F : Type*} [Field F] (b u X Y : F)
    (hu : u ≠ 0) (h : Y ^ 2 = X ^ 3 + u ^ 6 * b) :
    (Y / u ^ 3) ^ 2 = (X / u ^ 2) ^ 3 + b := by
  have hu6 : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
  apply mul_right_cancel₀ hu6
  have hL : (Y / u ^ 3) ^ 2 * u ^ 6 = Y ^ 2 := by field_simp [hu]
  have hR : ((X / u ^ 2) ^ 3 + b) * u ^ 6 = X ^ 3 + u ^ 6 * b := by field_simp [hu]
  rw [hL, hR]
  exact h

/-- Exact two-sided bijection between `E_b` and `E_{u^6 * b}` for `u ≠ 0`. -/
theorem sextic_bijection {F : Type*} [Field F] (u x y X Y : F) (hu : u ≠ 0) :
    ((u ^ 2 * x) / u ^ 2 = x ∧ (u ^ 3 * y) / u ^ 3 = y) ∧
    (u ^ 2 * (X / u ^ 2) = X ∧ u ^ 3 * (Y / u ^ 3) = Y) := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  exact ⟨⟨mul_div_cancel_left₀ x hu2, mul_div_cancel_left₀ y hu3⟩,
         ⟨mul_div_cancel₀ X hu2, mul_div_cancel₀ Y hu3⟩⟩

/-- Weight-12 discriminant scaling of `E_b` (`Δ(E_b) = -432 * b^2`) under `b ↦ u^6 * b`. -/
theorem sextic_discriminant_scaling {R : Type*} [CommRing R] (b u : R) :
    -432 * (u ^ 6 * b) ^ 2 = u ^ 12 * (-432 * b ^ 2) := by
  ring

/-- `G_6 = ⟨φ, [-1]⟩` equivariance of sextic scaling: commutes with both point negation
`(x, -y)` and the CM endomorphism `φ(x, y) = (ω * x, y)`. -/
theorem sextic_g6_equivariant {R : Type*} [CommRing R] (u ω x y : R) :
    (u ^ 2 * x = u ^ 2 * x ∧ u ^ 3 * (-y) = -(u ^ 3 * y)) ∧
    (u ^ 2 * (ω * x) = ω * (u ^ 2 * x) ∧ u ^ 3 * y = u ^ 3 * y) := by
  refine ⟨⟨rfl, by ring⟩, ⟨by ring, rfl⟩⟩

/-- Chord-addition group-homomorphism preservation: under `(x, y) ↦ (u^2 * x, u^3 * y)`
with `u ≠ 0` and `x1 ≠ x2`, the chord slope scales by `u` and the sum scales by `(u^2, u^3)`. -/
theorem sextic_chord_hom {F : Type*} [Field F] (u x1 y1 x2 y2 : F)
    (hu : u ≠ 0) (hx : x1 ≠ x2) :
    let lam := (y2 - y1) / (x2 - x1)
    let x3 := lam ^ 2 - x1 - x2
    let y3 := lam * (x1 - x3) - y1
    let lam' := (u ^ 3 * y2 - u ^ 3 * y1) / (u ^ 2 * x2 - u ^ 2 * x1)
    let x3' := lam' ^ 2 - u ^ 2 * x1 - u ^ 2 * x2
    let y3' := lam' * (u ^ 2 * x1 - x3') - u ^ 3 * y1
    lam' = u * lam ∧ x3' = u ^ 2 * x3 ∧ y3' = u ^ 3 * y3 := by
  have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx.symm
  have hlam : (u ^ 3 * y2 - u ^ 3 * y1) / (u ^ 2 * x2 - u ^ 2 * x1) =
      u * ((y2 - y1) / (x2 - x1)) := by
    have hnum : u ^ 3 * y2 - u ^ 3 * y1 = u ^ 3 * (y2 - y1) := by ring
    have hden : u ^ 2 * x2 - u ^ 2 * x1 = u ^ 2 * (x2 - x1) := by ring
    rw [hnum, hden]
    field_simp [hu, hdx]
  dsimp only
  rw [hlam]
  refine ⟨rfl, by ring, by ring⟩

/-- Tangent-doubling group-homomorphism preservation on `E_b : y^2 = x^3 + b` (`a = 0`):
for `2 ≠ 0`, `u ≠ 0`, `y ≠ 0`, the tangent slope scales by `u` and `[2]P` scales by `(u^2, u^3)`. -/
theorem sextic_tangent_hom {F : Type*} [Field F] (u x y : F)
    (h2 : (2 : F) ≠ 0) (hu : u ≠ 0) (hy : y ≠ 0) :
    let lam := (3 * x ^ 2) / (2 * y)
    let x3 := lam ^ 2 - 2 * x
    let y3 := lam * (x - x3) - y
    let lam' := (3 * (u ^ 2 * x) ^ 2) / (2 * (u ^ 3 * y))
    let x3' := lam' ^ 2 - 2 * (u ^ 2 * x)
    let y3' := lam' * (u ^ 2 * x - x3') - u ^ 3 * y
    lam' = u * lam ∧ x3' = u ^ 2 * x3 ∧ y3' = u ^ 3 * y3 := by
  have hlam : (3 * (u ^ 2 * x) ^ 2) / (2 * (u ^ 3 * y)) = u * ((3 * x ^ 2) / (2 * y)) := by
    field_simp [h2, hu, hy]
  dsimp only
  rw [hlam]
  refine ⟨rfl, by ring, by ring⟩

/-- Order-6 automorphism specialization: whenever `u^6 = 1`, `E_{u^6 * b} = E_b` and
`(x, y) ↦ (u^2 * x, u^3 * y)` maps `E_b` into itself. -/
theorem sextic_aut_of_pow_six_eq_one {R : Type*} [CommRing R] (b u x y : R)
    (hu6 : u ^ 6 = 1) (h : y ^ 2 = x ^ 3 + b) :
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + b := by
  have hf := sextic_fwd_commRing b u x y h
  rwa [hu6, one_mul] at hf

/-- Multiplicative group action of sextic scaling (`u = 1` and composition `u2 * u1`). -/
theorem sextic_scale_action {R : Type*} [CommRing R] (b u1 u2 x y : R) :
    ((1 : R) ^ 6 * b = b ∧ (1 : R) ^ 2 * x = x ∧ (1 : R) ^ 3 * y = y) ∧
    (u2 ^ 6 * (u1 ^ 6 * b) = (u2 * u1) ^ 6 * b ∧
     u2 ^ 2 * (u1 ^ 2 * x) = (u2 * u1) ^ 2 * x ∧
     u2 ^ 3 * (u1 ^ 3 * y) = (u2 * u1) ^ 3 * y) := by
  refine ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩⟩

end ECDLP.R971J0
