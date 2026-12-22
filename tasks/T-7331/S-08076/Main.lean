import Mathlib

namespace ECDLP.R350J0

/-- Projective forward map from the Fermat cubic `U^3 + V^3 + W^3 = 0`
to the Weierstrass cubic `Y^2 Z = X^3 - 432 c^6 Z^3`:
`(U : V : W) |-> (-12 c^2 W : 36 c^3 (U - V) : U + V)`. -/
def forward {R : Type*} [CommRing R] (c U V W : R) : R × R × R :=
  (-12 * c ^ 2 * W, 36 * c ^ 3 * (U - V), U + V)

/-- Componentwise scaling of a projective triple by a common factor. -/
def scale1 {R : Type*} [CommRing R] (lam : R) (P : R × R × R) : R × R × R :=
  (lam * P.1, lam * P.2.1, lam * P.2.2)

/-- The forward map is homogeneous of degree one in `(U, V, W)`. -/
theorem forward_scale {R : Type*} [CommRing R] (c lam U V W : R) :
    forward c (lam * U) (lam * V) (lam * W) =
      scale1 lam (forward c U V W) := by
  ext <;> simp only [forward, scale1] <;> ring

/-- The forward image of a point on the Fermat cubic lies on
`Y^2 Z = X^3 - 432 c^6 Z^3`. -/
theorem forward_on_curve {R : Type*} [CommRing R] (c U V W : R)
    (h : U ^ 3 + V ^ 3 + W ^ 3 = 0) :
    (36 * c ^ 3 * (U - V)) ^ 2 * (U + V) =
      (-12 * c ^ 2 * W) ^ 3 - 432 * c ^ 6 * (U + V) ^ 3 := by
  linear_combination (1728 * c ^ 6) * h

/-- The flex `(1 : -1 : 0)` maps to the point at infinity `(0 : Y : 0)`. -/
theorem forward_flex_to_infinity {R : Type*} [CommRing R] (c U : R) :
    (forward c U (-U) 0).1 = 0 ∧ (forward c U (-U) 0).2.2 = 0 := by
  simp [forward]

/-- `ECDLP.R350J0.H1`: the explicit projective forward map sends the
Fermat cubic `U^3 + V^3 + W^3 = 0` to the Weierstrass cubic
`Y^2 Z = X^3 - 432 c^6 Z^3`, is homogeneous of degree one, and sends
the flex `(1 : -1 : 0)` to infinity. -/
theorem H1 {R : Type*} [CommRing R] (c U V W : R)
    (h : U ^ 3 + V ^ 3 + W ^ 3 = 0) :
    (36 * c ^ 3 * (U - V)) ^ 2 * (U + V) =
        (-12 * c ^ 2 * W) ^ 3 - 432 * c ^ 6 * (U + V) ^ 3 ∧
      (∀ lam : R, forward c (lam * U) (lam * V) (lam * W) =
        scale1 lam (forward c U V W)) ∧
      (U + V = 0 → W = 0 →
        (forward c U V W).1 = 0 ∧ (forward c U V W).2.2 = 0) := by
  refine ⟨forward_on_curve c U V W h, ?_, ?_⟩
  · intro lam
    exact forward_scale c lam U V W
  · intro hsum hW
    simp [forward, hsum, hW]

end ECDLP.R350J0
