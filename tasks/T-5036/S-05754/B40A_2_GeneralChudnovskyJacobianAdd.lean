import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B40A_2

structure ChudPt (R : Type*) where
  X : R
  Y : R
  Z : R
  Z2 : R
  Z3 : R

def chudAdd {R : Type*} [CommRing R] (P Q : ChudPt R) : ChudPt R :=
  let U1 := P.X * Q.Z2
  let U2 := Q.X * P.Z2
  let S1 := P.Y * Q.Z3
  let S2 := Q.Y * P.Z3
  let H := U2 - U1
  let r := S2 - S1
  let HH := H ^ 2
  let HHH := H * HH
  let V := U1 * HH
  let X3 := r ^ 2 - HHH - 2 * V
  let Y3 := r * (V - X3) - S1 * HHH
  let Z3 := P.Z * Q.Z * H
  let Z32 := Z3 ^ 2
  { X := X3, Y := Y3, Z := Z3, Z2 := Z32, Z3 := Z3 * Z32 }

def affineAdd {F : Type*} [Field F] (x1 y1 x2 y2 : F) : F × F :=
  let s := (y2 - y1) / (x2 - x1)
  let x3 := s ^ 2 - x1 - x2
  (x3, s * (x1 - x3) - y1)

/-- General `(a, b)` Full Chudnovsky-Jacobian `(X, Y, Z, Z^2, Z^3)` Addition (`11M+3S`) Cached-Power
    Invariant Preservation & `CommRing` Syzygy Curve Closure Theorem. -/
theorem general_chudnovsky_add_invariant_and_closure {R : Type*} [CommRing R]
    (a b : R) (P Q : ChudPt R)
    (hP2 : P.Z2 = P.Z ^ 2) (hP3 : P.Z3 = P.Z ^ 3)
    (hQ2 : Q.Z2 = Q.Z ^ 2) (hQ3 : Q.Z3 = Q.Z ^ 3)
    (honP : P.Y ^ 2 = P.X ^ 3 + a * P.X * P.Z ^ 4 + b * P.Z ^ 6)
    (honQ : Q.Y ^ 2 = Q.X ^ 3 + a * Q.X * Q.Z ^ 4 + b * Q.Z ^ 6) :
    let R3 := chudAdd P Q
    R3.Z2 = R3.Z ^ 2 ∧ R3.Z3 = R3.Z ^ 3 ∧
    R3.Y ^ 2 = R3.X ^ 3 + a * R3.X * R3.Z ^ 4 + b * R3.Z ^ 6 := by
  unfold chudAdd; dsimp only
  refine ⟨rfl, by ring, ?_⟩
  rw [hP2, hP3, hQ2, hQ3]
  set E1 := P.Y ^ 2 - (P.X ^ 3 + a * P.X * P.Z ^ 4 + b * P.Z ^ 6)
  set E2 := Q.Y ^ 2 - (Q.X ^ 3 + a * Q.X * Q.Z ^ 4 + b * Q.Z ^ 6)
  have hE1 : E1 = 0 := sub_eq_zero.mpr honP
  have hE2 : E2 = 0 := sub_eq_zero.mpr honQ
  set U1 := P.X * Q.Z ^ 2
  set U2 := Q.X * P.Z ^ 2
  set H := U2 - U1
  set r := Q.Y * P.Z ^ 3 - P.Y * Q.Z ^ 3
  set X3 := r ^ 2 - H * H ^ 2 - 2 * (U1 * H ^ 2)
  apply sub_eq_zero.mp
  calc (r * (U1 * H ^ 2 - X3) - P.Y * Q.Z ^ 3 * (H * H ^ 2)) ^ 2 -
       (X3 ^ 3 + a * X3 * (P.Z * Q.Z * H) ^ 4 + b * (P.Z * Q.Z * H) ^ 6)
      = H ^ 3 * Q.Z ^ 6 * (H ^ 2 * U2 - X3) * E1 +
        H ^ 3 * P.Z ^ 6 * (X3 - H ^ 2 * U1) * E2 := by
          dsimp only [E1, E2, X3, r, H, U1, U2]; ring
    _ = 0 := by rw [hE1, hE2]; ring

theorem general_chudnovsky_add_affine_equiv {F : Type*} [Field F]
    (P Q : ChudPt F) (hP2 : P.Z2 = P.Z ^ 2) (hP3 : P.Z3 = P.Z ^ 3)
    (hQ2 : Q.Z2 = Q.Z ^ 2) (hQ3 : Q.Z3 = Q.Z ^ 3)
    (hZP : P.Z ≠ 0) (hZQ : Q.Z ≠ 0) (hne : P.X / P.Z ^ 2 ≠ Q.X / Q.Z ^ 2) :
    let R3 := chudAdd P Q
    R3.Z ≠ 0 ∧ (R3.X / R3.Z ^ 2, R3.Y / R3.Z ^ 3) =
      affineAdd (P.X / P.Z ^ 2) (P.Y / P.Z ^ 3) (Q.X / Q.Z ^ 2) (Q.Y / Q.Z ^ 3) := by
  unfold chudAdd affineAdd; dsimp only
  rw [hP2, hP3, hQ2, hQ3]
  set H := Q.X * P.Z ^ 2 - P.X * Q.Z ^ 2
  have hH : H ≠ 0 := by
    intro h0; apply hne
    field_simp [hZP, hZQ]
    calc P.X * Q.Z ^ 2 = Q.X * P.Z ^ 2 - H := by dsimp only [H]; ring
      _ = Q.X * P.Z ^ 2 := by rw [h0, sub_zero]
      _ = P.Z ^ 2 * Q.X := mul_comm _ _
  have hdx : Q.X / Q.Z ^ 2 - P.X / P.Z ^ 2 = H / (P.Z ^ 2 * Q.Z ^ 2) := by
    dsimp only [H]; field_simp [hZP, hZQ]
  rw [hdx]
  refine ⟨mul_ne_zero (mul_ne_zero hZP hZQ) hH, ?_⟩
  apply Prod.ext
  · field_simp [hZP, hZQ, hH]; dsimp only [H]; ring
  · field_simp [hZP, hZQ, hH]; dsimp only [H]; ring

end B40A_2
