import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B66G_1

def projCurve {R : Type*} [CommRing R] (a b X Y Z : R) : R :=
  Y ^ 2 * Z - X ^ 3 - a * X * Z ^ 2 - b * Z ^ 3

def addCMO2 {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let U1 := Y2 * Z1
  let U2 := Y1 * Z2
  let V1 := X2 * Z1
  let V2 := X1 * Z2
  let u := U1 - U2
  let v := V1 - V2
  let R0 := v ^ 2 * V2
  let A := u ^ 2 * Z1 * Z2 - v ^ 3 - 2 * R0
  (v * A, u * (R0 - A) - v ^ 3 * U2, v ^ 3 * Z1 * Z2)

/-- `Cohen-Miyaji-Ono` (ASIACRYPT 1998) Full Homogeneous Projective Addition `add-1998-cmo-2` (`12M+2S`):
    Exact One-Line Pure-`CommRing` Curve Syzygy, Unconditional Closure & Bi-Projective Scaling Equivariance. -/
theorem projective_add_1998_cmo_2_syzygy {R : Type*} [CommRing R]
    (a b X1 Y1 Z1 X2 Y2 Z2 : R) :
    let U1 := Y2 * Z1
    let U2 := Y1 * Z2
    let V1 := X2 * Z1
    let V2 := X1 * Z2
    let u := U1 - U2
    let v := V1 - V2
    let R0 := v ^ 2 * V2
    let A := u ^ 2 * Z1 * Z2 - v ^ 3 - 2 * R0
    let P3 := addCMO2 X1 Y1 Z1 X2 Y2 Z2
    (projCurve a b P3.1 P3.2.1 P3.2.2 =
      v ^ 6 * (Z2 ^ 3 * (v ^ 2 * V1 - A) * projCurve a b X1 Y1 Z1 +
               Z1 ^ 3 * (A - R0) * projCurve a b X2 Y2 Z2)) ∧
    (projCurve a b X1 Y1 Z1 = 0 → projCurve a b X2 Y2 Z2 = 0 →
      projCurve a b P3.1 P3.2.1 P3.2.2 = 0) ∧
    (∀ lam1 lam2 : R,
      addCMO2 (lam1 * X1) (lam1 * Y1) (lam1 * Z1) (lam2 * X2) (lam2 * Y2) (lam2 * Z2) =
        ((lam1 * lam2) ^ 4 * P3.1, (lam1 * lam2) ^ 4 * P3.2.1, (lam1 * lam2) ^ 4 * P3.2.2)) := by
  dsimp only
  have hsyz :
      projCurve a b (addCMO2 X1 Y1 Z1 X2 Y2 Z2).1 (addCMO2 X1 Y1 Z1 X2 Y2 Z2).2.1
        (addCMO2 X1 Y1 Z1 X2 Y2 Z2).2.2 =
        (X2 * Z1 - X1 * Z2) ^ 6 *
          (Z2 ^ 3 *
             ((X2 * Z1 - X1 * Z2) ^ 2 * (X2 * Z1) -
              ((Y2 * Z1 - Y1 * Z2) ^ 2 * Z1 * Z2 - (X2 * Z1 - X1 * Z2) ^ 3 -
               2 * ((X2 * Z1 - X1 * Z2) ^ 2 * (X1 * Z2)))) *
             projCurve a b X1 Y1 Z1 +
           Z1 ^ 3 *
             (((Y2 * Z1 - Y1 * Z2) ^ 2 * Z1 * Z2 - (X2 * Z1 - X1 * Z2) ^ 3 -
               2 * ((X2 * Z1 - X1 * Z2) ^ 2 * (X1 * Z2))) -
              (X2 * Z1 - X1 * Z2) ^ 2 * (X1 * Z2)) *
             projCurve a b X2 Y2 Z2) := by
    unfold projCurve addCMO2
    dsimp only
    ring
  refine ⟨hsyz, ?_, ?_⟩
  · intro h1 h2
    rw [hsyz, h1, h2]; ring
  · intro lam1 lam2
    unfold addCMO2; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

end B66G_1
