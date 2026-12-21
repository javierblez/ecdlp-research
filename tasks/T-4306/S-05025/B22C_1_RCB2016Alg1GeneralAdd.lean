import Mathlib.Tactic.Ring

namespace B22C_1

def projRes {R : Type*} [CommRing R] (a b X Y Z : R) : R :=
  Y ^ 2 * Z - (X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3)

/-- Renes-Costello-Batina (Eurocrypt 2016) Algorithm 1 exception-free complete projective addition
    for general short-Weierstrass curves `Y^2*Z = X^3 + a*X*Z^2 + b*Z^3` over ANY `CommRing R`. -/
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

/-- Renes-Costello-Batina (2016) Algorithm 3 complete projective doubling (for unified comparison). -/
def rcbAlg3 {R : Type*} [CommRing R] (a b X Y Z : R) : R × R × R :=
  let t0 := X ^ 2; let t1 := Y ^ 2; let t2 := Z ^ 2
  let t3 := 2 * X * Y; let t4 := 2 * X * Z; let t5 := 2 * Y * Z
  let U := a * t4 + 3 * b * t2
  let V := a * t0 + 3 * b * t4 - a ^ 2 * t2
  let W := 3 * t0 + a * t2
  (t3 * (t1 - U) - t5 * V,
   W * V + (t1 + U) * (t1 - U),
   8 * Y ^ 3 * Z)

/-- RCB (2016) Algorithm 1 General `(a, b)` Complete Projective Addition Laws over ANY `CommRing R`:
    1. Exact commutativity: `rcbAlg1 a b P Q = rcbAlg1 a b Q P`.
    2. Exception-free identity: `rcbAlg1 a b 0 1 0 X Y Z = (Y*X, Y*Y, Y*Z)`.
    3. Exception-free inverse: `rcbAlg1 a b X Y Z X (-Y) Z` has `X3 = 0` and `Z3 = 0` (infinity!).
    4. Exact unified self-addition: whenever `projRes a b X Y Z = 0`, `rcbAlg1 a b P P = rcbAlg3 a b P`! -/
theorem rcb_alg1_general_complete_add_laws {R : Type*} [CommRing R]
    (a b X1 Y1 Z1 X2 Y2 Z2 : R) (h1 : projRes a b X1 Y1 Z1 = 0) :
    (rcbAlg1 a b X1 Y1 Z1 X2 Y2 Z2 = rcbAlg1 a b X2 Y2 Z2 X1 Y1 Z1) ∧
    (rcbAlg1 a b 0 1 0 X1 Y1 Z1 = (Y1 * X1, Y1 * Y1, Y1 * Z1)) ∧
    ((rcbAlg1 a b X1 Y1 Z1 X1 (-Y1) Z1).1 = 0 ∧ (rcbAlg1 a b X1 Y1 Z1 X1 (-Y1) Z1).2.2 = 0) ∧
    (rcbAlg1 a b X1 Y1 Z1 X1 Y1 Z1 = rcbAlg3 a b X1 Y1 Z1) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · unfold rcbAlg1; apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold rcbAlg1; apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · unfold rcbAlg1; dsimp only; ring
  · unfold rcbAlg1; dsimp only; ring
  · unfold rcbAlg1 rcbAlg3
    apply Prod.ext; · ring
    apply Prod.ext; · ring
    have hz :
        ((Y1 + Z1) * (Y1 + Z1) - (Y1 * Y1 + Z1 * Z1)) *
          (Y1 * Y1 + (a * ((X1 + Z1) * (X1 + Z1) - (X1 * X1 + Z1 * Z1)) + 3 * b * (Z1 * Z1))) +
        ((X1 + Y1) * (X1 + Y1) - (X1 * X1 + Y1 * Y1)) * (3 * (X1 * X1) + a * (Z1 * Z1)) -
        8 * Y1 ^ 3 * Z1 = -6 * Y1 * projRes a b X1 Y1 Z1 := by
      unfold projRes; ring
    have h0 :
        ((Y1 + Z1) * (Y1 + Z1) - (Y1 * Y1 + Z1 * Z1)) *
          (Y1 * Y1 + (a * ((X1 + Z1) * (X1 + Z1) - (X1 * X1 + Z1 * Z1)) + 3 * b * (Z1 * Z1))) +
        ((X1 + Y1) * (X1 + Y1) - (X1 * X1 + Y1 * Y1)) * (3 * (X1 * X1) + a * (Z1 * Z1)) -
        8 * Y1 ^ 3 * Z1 = 0 := by rw [hz, h1]; ring
    exact sub_eq_zero.mp h0

end B22C_1
