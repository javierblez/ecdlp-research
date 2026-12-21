import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B29E_2

def rcbAlg1 {R : Type*} [CommRing R] (a b X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let t0 := X1 * X2
  let t1 := Y1 * Y2
  let t2 := Z1 * Z2
  let t3 := (X1 + Y1) * (X2 + Y2) - (t0 + t1)
  let t4 := (X1 + Z1) * (X2 + Z2) - (t0 + t2)
  let t5 := (Y1 + Z1) * (Y2 + Z2) - (t1 + t2)
  let U := a * t4 + 3 * b * t2
  let V := a * t0 + 3 * b * t4 - a ^ 2 * t2
  let W := 3 * t0 + a * t2
  (t3 * (t1 - U) - t5 * V,
   W * V + (t1 + U) * (t1 - U),
   t5 * (t1 + U) + t3 * W)

/-- Renes-Costello-Batina (EUROCRYPT 2016) Algorithm 2: Complete Mixed Addition (`Z2 = 1`) for general `(a, b)`. -/
def rcbAlg2 {R : Type*} [CommRing R] (a b X1 Y1 Z1 x2 y2 : R) : R × R × R :=
  let t0 := X1 * x2
  let t1 := Y1 * y2
  let t3 := (X1 + Y1) * (x2 + y2) - (t0 + t1)
  let t4 := x2 * Z1 + X1
  let t5 := y2 * Z1 + Y1
  let U := a * t4 + 3 * b * Z1
  let V := a * t0 + 3 * b * t4 - a ^ 2 * Z1
  let W := 3 * t0 + a * Z1
  (t3 * (t1 - U) - t5 * V,
   W * V + (t1 + U) * (t1 - U),
   t5 * (t1 + U) + t3 * W)

def rcbAlg3 {R : Type*} [CommRing R] (a b X Y Z : R) : R × R × R :=
  let t0 := X ^ 2; let t1 := Y ^ 2; let t2 := Z ^ 2
  let t3 := 2 * X * Y; let t4 := 2 * X * Z; let t5 := 2 * Y * Z
  let U := a * t4 + 3 * b * t2
  let V := a * t0 + 3 * b * t4 - a ^ 2 * t2
  let W := 3 * t0 + a * t2
  (t3 * (t1 - U) - t5 * V,
   W * V + (t1 + U) * (t1 - U),
   8 * Y ^ 3 * Z)

/-- Renes-Costello-Batina (2016) Algorithm 2 General `(a, b)` Complete Mixed Addition (`Z2 = 1`)
    Theorem over ANY `CommRing R`. -/
theorem rcb_alg2_general_mixed_add {R : Type*} [CommRing R]
    (a b X1 Y1 Z1 x2 y2 : R) (hon : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    (rcbAlg2 a b X1 Y1 Z1 x2 y2 = rcbAlg1 a b X1 Y1 Z1 x2 y2 1) ∧
    (rcbAlg2 a b 0 1 0 x2 y2 = (y2 * x2, y2 ^ 2, y2)) ∧
    ((rcbAlg2 a b x2 (-y2) 1 x2 y2).1 = 0 ∧ (rcbAlg2 a b x2 (-y2) 1 x2 y2).2.2 = 0) ∧
    (rcbAlg2 a b x2 y2 1 x2 y2 = rcbAlg3 a b x2 y2 1) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · unfold rcbAlg2 rcbAlg1; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · unfold rcbAlg2; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · unfold rcbAlg2; dsimp only; ring
  · unfold rcbAlg2; dsimp only; ring
  · unfold rcbAlg2 rcbAlg3; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) ?_)
    have hb : b = y2 ^ 2 - x2 ^ 3 - a * x2 := by
      calc b = (x2 ^ 3 + a * x2 + b) - x2 ^ 3 - a * x2 := by ring
        _ = y2 ^ 2 - x2 ^ 3 - a * x2 := by rw [← hon]
    rw [hb]; ring

end B29E_2
