import Mathlib.Tactic.Ring

namespace B05B_2

/-- Explicit `j = 0` scalar tripling `[3](x, y)` in weighted Jacobian coordinates `(X3, Y3, Z3)`
    with denominator `Z3 = 3 * x * (x^3 + 4*b) = ψ_3(0, b, x)` (derived from composing
    `ψ_{-27b} ∘ ψ_b` and rescaling `Z ↦ 3*Z`). -/
def j0TripX {R : Type*} [CommRing R] (b x : R) : R :=
  (x ^ 3 + 4 * b) ^ 3 - 108 * b * x ^ 6

def j0TripY {R : Type*} [CommRing R] (b x y : R) : R :=
  -(y * (x ^ 3 - 8 * b) * ((x ^ 3 + 4 * b) ^ 3 + 216 * b * x ^ 6))

def j0TripZ {R : Type*} [CommRing R] (b x : R) : R :=
  3 * x * (x ^ 3 + 4 * b)

/-- Exact `j = 0` Jacobian tripling curve preservation `Y3^2 = X3^3 + b * Z3^6` over any `CommRing R`. -/
theorem j0_tripling_on_curve {R : Type*} [CommRing R] (b x y : R)
    (h : y ^ 2 = x ^ 3 + b) :
    j0TripY b x y ^ 2 = j0TripX b x ^ 3 + b * j0TripZ b x ^ 6 := by
  unfold j0TripX j0TripY j0TripZ
  calc
    (-(y * (x ^ 3 - 8 * b) * ((x ^ 3 + 4 * b) ^ 3 + 216 * b * x ^ 6))) ^ 2
        = y ^ 2 * (x ^ 3 - 8 * b) ^ 2 * ((x ^ 3 + 4 * b) ^ 3 + 216 * b * x ^ 6) ^ 2 := by ring
    _ = (x ^ 3 + b) * (x ^ 3 - 8 * b) ^ 2 * ((x ^ 3 + 4 * b) ^ 3 + 216 * b * x ^ 6) ^ 2 := by rw [h]
    _ = ((x ^ 3 + 4 * b) ^ 3 - 108 * b * x ^ 6) ^ 3 + b * (3 * x * (x ^ 3 + 4 * b)) ^ 6 := by ring

/-- Exact `G_3` CM-equivariance of `j = 0` tripling: `(j0TripX, j0TripY, j0TripZ)` at `(w*x, y)`
    equals `(X3, Y3, w*Z3)`, which in Jacobian weight is `(w*X3, Y3, Z3) = φ([3]P)`. -/
theorem j0_tripling_phi_equiv {R : Type*} [CommRing R] (b w x y : R) (hw : w ^ 3 = 1) :
    j0TripX b (w * x) = j0TripX b x ∧
    j0TripY b (w * x) y = j0TripY b x y ∧
    j0TripZ b (w * x) = w * j0TripZ b x := by
  unfold j0TripX j0TripY j0TripZ
  have hwx3 : (w * x) ^ 3 = x ^ 3 := by
    calc (w * x) ^ 3 = w ^ 3 * x ^ 3 := by ring
      _ = 1 * x ^ 3 := by rw [hw]
      _ = x ^ 3 := by ring
  have hwx6 : (w * x) ^ 6 = x ^ 6 := by
    calc (w * x) ^ 6 = ((w * x) ^ 3) ^ 2 := by ring
      _ = (x ^ 3) ^ 2 := by rw [hwx3]
      _ = x ^ 6 := by ring
  refine ⟨by rw [hwx3, hwx6], by rw [hwx3, hwx6], ?_⟩
  rw [hwx3]
  ring

end B05B_2
