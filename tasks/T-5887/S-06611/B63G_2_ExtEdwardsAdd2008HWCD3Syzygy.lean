import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B63G_2

def extCurve {R : Type*} [CommRing R] (d X Y Z : R) : R :=
  (Y ^ 2 - X ^ 2) * Z ^ 2 - Z ^ 4 - d * X ^ 2 * Y ^ 2

/-- `Hisil-Wong-Carter-Dawson` (ASIACRYPT 2008) Dedicated Extended Twisted Edwards `a = -1` Addition
    `add-2008-hwcd-3` (`8M`): Unconditional Segre Invariant & Exact Pure-`CommRing` Curve Syzygy. -/
theorem ext_edwards_add_2008_hwcd_3_syzygy {R : Type*} [CommRing R]
    (d X1 Y1 T1 Z1 X2 Y2 T2 Z2 : R) :
    let A := (Y1 - X1) * (Y2 - X2)
    let B := (Y1 + X1) * (Y2 + X2)
    let C := 2 * d * T1 * T2
    let D := 2 * Z1 * Z2
    let E := B - A
    let F := D - C
    let G := D + C
    let H := B + A
    let X3 := E * F
    let Y3 := G * H
    let T3 := E * H
    let Z3 := F * G
    (X3 * Y3 = T3 * Z3) ∧
    (T1 * Z1 = X1 * Y1 → T2 * Z2 = X2 * Y2 →
      let z := Z1 * Z2
      let W := d * X1 * Y1 * X2 * Y2
      let L1 := (Y1 ^ 2 - X1 ^ 2) * Z1 ^ 2
      let R1 := Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2
      let L2 := (Y2 ^ 2 - X2 ^ 2) * Z2 ^ 2
      let R2 := Z2 ^ 4 + d * X2 ^ 2 * Y2 ^ 2
      z ^ 4 * extCurve d X3 Y3 Z3 =
        16 * F ^ 2 * G ^ 2 *
          ((z ^ 4 + W ^ 2) * (L1 * L2 - R1 * R2) -
           d * X1 ^ 2 * Y1 ^ 2 * Z1 ^ 4 * (L2 ^ 2 - R2 ^ 2) -
           d * X2 ^ 2 * Y2 ^ 2 * Z2 ^ 4 * (L1 ^ 2 - R1 ^ 2))) ∧
    (T1 * Z1 = X1 * Y1 → T2 * Z2 = X2 * Y2 →
      extCurve d X1 Y1 Z1 = 0 → extCurve d X2 Y2 Z2 = 0 →
      (Z1 * Z2) ^ 4 * extCurve d X3 Y3 Z3 = 0) := by
  dsimp only
  set A := (Y1 - X1) * (Y2 - X2)
  set B := (Y1 + X1) * (Y2 + X2)
  set C := 2 * d * T1 * T2
  set D := 2 * Z1 * Z2
  set E := B - A
  set F := D - C
  set G := D + C
  set H := B + A
  have hsegre : (E * F) * (G * H) = (E * H) * (F * G) := by ring
  have hsyz : T1 * Z1 = X1 * Y1 → T2 * Z2 = X2 * Y2 →
      (Z1 * Z2) ^ 4 * extCurve d (E * F) (G * H) (F * G) =
        16 * F ^ 2 * G ^ 2 *
          (((Z1 * Z2) ^ 4 + (d * X1 * Y1 * X2 * Y2) ^ 2) *
             (((Y1 ^ 2 - X1 ^ 2) * Z1 ^ 2) * ((Y2 ^ 2 - X2 ^ 2) * Z2 ^ 2) -
              (Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2) * (Z2 ^ 4 + d * X2 ^ 2 * Y2 ^ 2)) -
           d * X1 ^ 2 * Y1 ^ 2 * Z1 ^ 4 *
             (((Y2 ^ 2 - X2 ^ 2) * Z2 ^ 2) ^ 2 - (Z2 ^ 4 + d * X2 ^ 2 * Y2 ^ 2) ^ 2) -
           d * X2 ^ 2 * Y2 ^ 2 * Z2 ^ 4 *
             (((Y1 ^ 2 - X1 ^ 2) * Z1 ^ 2) ^ 2 - (Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2) ^ 2)) := by
    intro hT1 hT2
    set z := Z1 * Z2
    set W := d * X1 * Y1 * X2 * Y2
    have hCz : C * z = 2 * W := by
      dsimp only [C, z, W]
      calc 2 * d * T1 * T2 * (Z1 * Z2) = 2 * d * (T1 * Z1) * (T2 * Z2) := by ring
        _ = 2 * d * (X1 * Y1) * (X2 * Y2) := by rw [hT1, hT2]
        _ = 2 * (d * X1 * Y1 * X2 * Y2) := by ring
    have hFz : F * z = 2 * (z ^ 2 - W) := by
      dsimp only [F, D, z]
      calc (2 * Z1 * Z2 - C) * (Z1 * Z2) = 2 * (Z1 * Z2) ^ 2 - C * (Z1 * Z2) := by ring
        _ = 2 * ((Z1 * Z2) ^ 2 - W) := by rw [hCz]; ring
    have hGz : G * z = 2 * (z ^ 2 + W) := by
      dsimp only [G, D, z]
      calc (2 * Z1 * Z2 + C) * (Z1 * Z2) = 2 * (Z1 * Z2) ^ 2 + C * (Z1 * Z2) := by ring
        _ = 2 * ((Z1 * Z2) ^ 2 + W) := by rw [hCz]; ring
    have hfact : z ^ 4 * extCurve d (E * F) (G * H) (F * G) =
        F ^ 2 * G ^ 2 * ((G * z) ^ 2 * H ^ 2 * z ^ 2 - E ^ 2 * (F * z) ^ 2 * z ^ 2 -
                         (F * z) ^ 2 * (G * z) ^ 2 - d * E ^ 2 * H ^ 2 * z ^ 4) := by
      unfold extCurve; ring
    rw [hfact, hFz, hGz]
    have hinner :
        (2 * (z ^ 2 + W)) ^ 2 * H ^ 2 * z ^ 2 - E ^ 2 * (2 * (z ^ 2 - W)) ^ 2 * z ^ 2 -
          (2 * (z ^ 2 - W)) ^ 2 * (2 * (z ^ 2 + W)) ^ 2 - d * E ^ 2 * H ^ 2 * z ^ 4 =
        16 * ((z ^ 4 + W ^ 2) *
                (((Y1 ^ 2 - X1 ^ 2) * Z1 ^ 2) * ((Y2 ^ 2 - X2 ^ 2) * Z2 ^ 2) -
                 (Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2) * (Z2 ^ 4 + d * X2 ^ 2 * Y2 ^ 2)) -
              d * X1 ^ 2 * Y1 ^ 2 * Z1 ^ 4 *
                (((Y2 ^ 2 - X2 ^ 2) * Z2 ^ 2) ^ 2 - (Z2 ^ 4 + d * X2 ^ 2 * Y2 ^ 2) ^ 2) -
              d * X2 ^ 2 * Y2 ^ 2 * Z2 ^ 4 *
                (((Y1 ^ 2 - X1 ^ 2) * Z1 ^ 2) ^ 2 - (Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2) ^ 2)) := by
      dsimp only [E, H, A, B, z, W]
      ring
    rw [hinner]; ring
  refine ⟨hsegre, hsyz, ?_⟩
  intro hT1 hT2 hE1 hE2
  rw [hsyz hT1 hT2]
  have h1 : (Y1 ^ 2 - X1 ^ 2) * Z1 ^ 2 = Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2 := by
    unfold extCurve at hE1
    calc (Y1 ^ 2 - X1 ^ 2) * Z1 ^ 2
        = ((Y1 ^ 2 - X1 ^ 2) * Z1 ^ 2 - Z1 ^ 4 - d * X1 ^ 2 * Y1 ^ 2) + (Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2) := by ring
      _ = Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2 := by rw [hE1, zero_add]
  have h2 : (Y2 ^ 2 - X2 ^ 2) * Z2 ^ 2 = Z2 ^ 4 + d * X2 ^ 2 * Y2 ^ 2 := by
    unfold extCurve at hE2
    calc (Y2 ^ 2 - X2 ^ 2) * Z2 ^ 2
        = ((Y2 ^ 2 - X2 ^ 2) * Z2 ^ 2 - Z2 ^ 4 - d * X2 ^ 2 * Y2 ^ 2) + (Z2 ^ 4 + d * X2 ^ 2 * Y2 ^ 2) := by ring
      _ = Z2 ^ 4 + d * X2 ^ 2 * Y2 ^ 2 := by rw [hE2, zero_add]
  rw [h1, h2]; ring

/-- Over any `IsDomain`, non-zero denominators `Z1 ≠ 0, Z2 ≠ 0` yield unconditional curve closure for `add-2008-hwcd-3`. -/
theorem ext_edwards_add_2008_hwcd_3_closure {R : Type*} [CommRing R] [IsDomain R]
    (d X1 Y1 T1 Z1 X2 Y2 T2 Z2 : R)
    (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0)
    (hT1 : T1 * Z1 = X1 * Y1) (hT2 : T2 * Z2 = X2 * Y2)
    (hE1 : extCurve d X1 Y1 Z1 = 0) (hE2 : extCurve d X2 Y2 Z2 = 0) :
    let A := (Y1 - X1) * (Y2 - X2)
    let B := (Y1 + X1) * (Y2 + X2)
    let C := 2 * d * T1 * T2
    let D := 2 * Z1 * Z2
    let E := B - A
    let F := D - C
    let G := D + C
    let H := B + A
    extCurve d (E * F) (G * H) (F * G) = 0 ∧ (E * F) * (G * H) = (E * H) * (F * G) := by
  dsimp only
  have hmain := ext_edwards_add_2008_hwcd_3_syzygy d X1 Y1 T1 Z1 X2 Y2 T2 Z2
  have h0 := hmain.2.2 hT1 hT2 hE1 hE2
  have hz4 : (Z1 * Z2) ^ 4 ≠ 0 := pow_ne_zero 4 (mul_ne_zero hZ1 hZ2)
  exact ⟨(mul_eq_zero.mp h0).resolve_left hz4, hmain.1⟩

end B63G_2
