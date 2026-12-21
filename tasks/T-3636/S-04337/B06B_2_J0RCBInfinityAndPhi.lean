import Mathlib.Tactic.Ring

namespace B06B_2

def rcbDblX {R : Type*} [CommRing R] (b X Y Z : R) : R :=
  2 * X * Y * (Y ^ 2 - 9 * b * Z ^ 2)

def rcbDblY {R : Type*} [CommRing R] (b Y Z : R) : R :=
  (Y ^ 2 - 9 * b * Z ^ 2) * (Y ^ 2 + 3 * b * Z ^ 2) + 24 * b * Y ^ 2 * Z ^ 2

def rcbDblZ {R : Type*} [CommRing R] (Y Z : R) : R :=
  8 * Y ^ 3 * Z

/-- Exception-freedom at infinity `O = (0 : Y : 0)`: doubling maps `(0, Y, 0)` cleanly to `(0, Y^4, 0)`. -/
theorem rcb_j0_at_infinity {R : Type*} [CommRing R] (b Y : R) :
    rcbDblX b 0 Y 0 = 0 ∧ rcbDblY b Y 0 = Y ^ 4 ∧ rcbDblZ Y 0 = 0 := by
  unfold rcbDblX rcbDblY rcbDblZ
  refine ⟨by ring, by ring, by ring⟩

/-- Exact 2-torsion annihilation: doubling `(X, 0, Z)` outputs `(0, -27*b^2*Z^4, 0) = O`. -/
theorem rcb_j0_at_two_torsion {R : Type*} [CommRing R] (b X Z : R) :
    rcbDblX b X 0 Z = 0 ∧ rcbDblY b 0 Z = -27 * b ^ 2 * Z ^ 4 ∧ rcbDblZ 0 Z = 0 := by
  unfold rcbDblX rcbDblY rcbDblZ
  refine ⟨by ring, by ring, by ring⟩

/-- Unconditional coordinate-level CM endomorphism equivariance `dbl(w*X, Y, Z) = (w*X3, Y3, Z3)`
    (linear in `X`, holding for EVERY scalar `w : R`, in particular cube roots `w^3 = 1`). -/
theorem rcb_j0_phi_equiv {R : Type*} [CommRing R] (b w X Y Z : R) :
    rcbDblX b (w * X) Y Z = w * rcbDblX b X Y Z ∧
    rcbDblY b Y Z = rcbDblY b Y Z ∧
    rcbDblZ Y Z = rcbDblZ Y Z := by
  unfold rcbDblX
  refine ⟨by ring, rfl, rfl⟩

end B06B_2
