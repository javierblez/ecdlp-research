import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B39A_1

def edAdd {R : Type*} [CommRing R] (d X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let A := Z1 * Z2
  let B := A ^ 2
  let C := X1 * X2
  let D := Y1 * Y2
  let E := d * C * D
  let F := B - E
  let G := B + E
  (A * F * ((X1 + Y1) * (X2 + Y2) - C - D), A * G * (D - C), F * G)

def edAffineAdd {F : Type*} [Field F] (d x1 y1 x2 y2 : F) : F × F :=
  let t := d * x1 * x2 * y1 * y2
  ((x1 * y2 + y1 * x2) / (1 + t), (y1 * y2 - x1 * x2) / (1 - t))

/-- Bernstein-Lange (ASIACRYPT 2007) Projective Edwards Addition `add-2007-bl` Exact `CommRing`
    Curve Closure & Commutativity Theorem. -/
theorem bl2007_proj_edwards_add_closure_and_comm {R : Type*} [CommRing R]
    (d X1 Y1 Z1 X2 Y2 Z2 : R) :
    let (X3, Y3, Z3) := edAdd d X1 Y1 Z1 X2 Y2 Z2
    ((X1 ^ 2 + Y1 ^ 2) * Z1 ^ 2 = Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2 →
     (X2 ^ 2 + Y2 ^ 2) * Z2 ^ 2 = Z2 ^ 4 + d * X2 ^ 2 * Y2 ^ 2 →
     (X3 ^ 2 + Y3 ^ 2) * Z3 ^ 2 = Z3 ^ 4 + d * X3 ^ 2 * Y3 ^ 2) ∧
    edAdd d X1 Y1 Z1 X2 Y2 Z2 = edAdd d X2 Y2 Z2 X1 Y1 Z1 := by
  dsimp only
  constructor
  · intro hon1 hon2
    unfold edAdd; dsimp only
    set A := Z1 * Z2
    set B := A ^ 2
    set C := X1 * X2
    set D := Y1 * Y2
    set E := d * C * D
    set F := B - E
    set G := B + E
    set U := (X1 + Y1) * (X2 + Y2) - C - D
    set V := D - C
    set S1 := X1 ^ 2 + Y1 ^ 2
    set S2 := X2 ^ 2 + Y2 ^ 2
    set P1 := d * X1 ^ 2 * Y1 ^ 2
    set P2 := d * X2 ^ 2 * Y2 ^ 2
    have hP1 : P1 = S1 * Z1 ^ 2 - Z1 ^ 4 := by
      dsimp only [P1, S1]
      calc d * X1 ^ 2 * Y1 ^ 2 = (Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2) - Z1 ^ 4 := by ring
        _ = (X1 ^ 2 + Y1 ^ 2) * Z1 ^ 2 - Z1 ^ 4 := by rw [hon1]
    have hP2 : P2 = S2 * Z2 ^ 2 - Z2 ^ 4 := by
      dsimp only [P2, S2]
      calc d * X2 ^ 2 * Y2 ^ 2 = (Z2 ^ 4 + d * X2 ^ 2 * Y2 ^ 2) - Z2 ^ 4 := by ring
        _ = (X2 ^ 2 + Y2 ^ 2) * Z2 ^ 2 - Z2 ^ 4 := by rw [hon2]
    apply sub_eq_zero.mp
    have hfac : ((A * F * U) ^ 2 + (A * G * V) ^ 2) * (F * G) ^ 2 -
        ((F * G) ^ 4 + d * (A * F * U) ^ 2 * (A * G * V) ^ 2) =
        F ^ 2 * G ^ 2 * (B * (B ^ 2 + P1 * P2) * S1 * S2 -
          B ^ 2 * (P1 * S2 ^ 2 + P2 * S1 ^ 2) - (B ^ 2 - P1 * P2) ^ 2) := by
      dsimp only [A, B, C, D, E, F, G, U, V, S1, S2, P1, P2]; ring
    rw [hfac, hP1, hP2]
    dsimp only [B, A]; ring
  · unfold edAdd; dsimp only
    apply Prod.ext
    · ring
    · apply Prod.ext <;> ring

theorem bl2007_proj_edwards_add_affine_equiv {F : Type*} [Field F]
    (d X1 Y1 Z1 X2 Y2 Z2 : F) (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0)
    (hp : 1 + d * (X1 / Z1) * (X2 / Z2) * (Y1 / Z1) * (Y2 / Z2) ≠ 0)
    (hm : 1 - d * (X1 / Z1) * (X2 / Z2) * (Y1 / Z1) * (Y2 / Z2) ≠ 0) :
    let (X3, Y3, Z3) := edAdd d X1 Y1 Z1 X2 Y2 Z2
    Z3 ≠ 0 ∧ (X3 / Z3, Y3 / Z3) = edAffineAdd d (X1 / Z1) (Y1 / Z1) (X2 / Z2) (Y2 / Z2) := by
  unfold edAdd edAffineAdd; dsimp only
  set Z12 := Z1 ^ 2 * Z2 ^ 2
  have hZ12 : Z12 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hZ1) (pow_ne_zero 2 hZ2)
  have hF : (Z1 * Z2) ^ 2 - d * (X1 * X2) * (Y1 * Y2) =
      Z12 * (1 - d * (X1 / Z1) * (X2 / Z2) * (Y1 / Z1) * (Y2 / Z2)) := by
    dsimp only [Z12]; field_simp [hZ1, hZ2]
  have hG : (Z1 * Z2) ^ 2 + d * (X1 * X2) * (Y1 * Y2) =
      Z12 * (1 + d * (X1 / Z1) * (X2 / Z2) * (Y1 / Z1) * (Y2 / Z2)) := by
    dsimp only [Z12]; field_simp [hZ1, hZ2]
  have hFne : (Z1 * Z2) ^ 2 - d * (X1 * X2) * (Y1 * Y2) ≠ 0 := by
    rw [hF]; exact mul_ne_zero hZ12 hm
  have hGne : (Z1 * Z2) ^ 2 + d * (X1 * X2) * (Y1 * Y2) ≠ 0 := by
    rw [hG]; exact mul_ne_zero hZ12 hp
  refine ⟨mul_ne_zero hFne hGne, ?_⟩
  apply Prod.ext
  · rw [div_eq_div_iff (mul_ne_zero hFne hGne) hp, hF, hG]; dsimp only [Z12]; field_simp [hZ1, hZ2]; ring
  · rw [div_eq_div_iff (mul_ne_zero hFne hGne) hm, hF, hG]; dsimp only [Z12]; field_simp [hZ1, hZ2]

end B39A_1
