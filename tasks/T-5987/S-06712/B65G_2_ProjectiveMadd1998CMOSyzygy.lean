import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B65G_2

def projCurve {R : Type*} [CommRing R] (a b X Y Z : R) : R :=
  Y ^ 2 * Z - X ^ 3 - a * X * Z ^ 2 - b * Z ^ 3

def maddCMO {R : Type*} [CommRing R] (X1 Y1 Z1 X2 Y2 : R) : R × R × R :=
  let u := Y2 * Z1 - Y1
  let v := X2 * Z1 - X1
  let R0 := v ^ 2 * X1
  let A := u ^ 2 * Z1 - v ^ 3 - 2 * R0
  (v * A, u * (R0 - A) - v ^ 3 * Y1, v ^ 3 * Z1)

/-- `Cohen-Miyaji-Ono` (ASIACRYPT 1998) Homogeneous Projective Mixed Addition `madd-1998-cmo` (`9M+2S`, `Z2 = 1`):
    Exact One-Line Pure-`CommRing` Curve Syzygy, Unconditional Closure & Projective Scaling Equivariance. -/
theorem projective_madd_1998_cmo_syzygy {R : Type*} [CommRing R]
    (a b X1 Y1 Z1 X2 Y2 : R) :
    let u := Y2 * Z1 - Y1
    let v := X2 * Z1 - X1
    let R0 := v ^ 2 * X1
    let A := u ^ 2 * Z1 - v ^ 3 - 2 * R0
    let P3 := maddCMO X1 Y1 Z1 X2 Y2
    (projCurve a b P3.1 P3.2.1 P3.2.2 =
      v ^ 6 * ((v ^ 2 * X2 * Z1 - A) * projCurve a b X1 Y1 Z1 +
               Z1 ^ 3 * (A - R0) * projCurve a b X2 Y2 1)) ∧
    (projCurve a b X1 Y1 Z1 = 0 → projCurve a b X2 Y2 1 = 0 →
      projCurve a b P3.1 P3.2.1 P3.2.2 = 0) ∧
    (∀ lam : R,
      maddCMO (lam * X1) (lam * Y1) (lam * Z1) X2 Y2 =
        (lam ^ 4 * P3.1, lam ^ 4 * P3.2.1, lam ^ 4 * P3.2.2)) := by
  dsimp only
  have hsyz :
      projCurve a b (maddCMO X1 Y1 Z1 X2 Y2).1 (maddCMO X1 Y1 Z1 X2 Y2).2.1 (maddCMO X1 Y1 Z1 X2 Y2).2.2 =
        (X2 * Z1 - X1) ^ 6 *
          (((X2 * Z1 - X1) ^ 2 * X2 * Z1 -
              ((Y2 * Z1 - Y1) ^ 2 * Z1 - (X2 * Z1 - X1) ^ 3 - 2 * ((X2 * Z1 - X1) ^ 2 * X1))) *
             projCurve a b X1 Y1 Z1 +
           Z1 ^ 3 *
             (((Y2 * Z1 - Y1) ^ 2 * Z1 - (X2 * Z1 - X1) ^ 3 - 2 * ((X2 * Z1 - X1) ^ 2 * X1)) -
              (X2 * Z1 - X1) ^ 2 * X1) *
             projCurve a b X2 Y2 1) := by
    unfold projCurve maddCMO
    dsimp only
    ring
  refine ⟨hsyz, ?_, ?_⟩
  · intro h1 h2
    rw [hsyz, h1, h2]; ring
  · intro lam
    unfold maddCMO; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

end B65G_2
