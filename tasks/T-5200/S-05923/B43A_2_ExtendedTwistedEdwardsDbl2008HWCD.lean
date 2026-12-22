import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B43A_2

def dbl2008HWCD {R : Type*} [CommRing R] (a X1 Y1 Z1 : R) : R × R × R × R :=
  let A := X1 ^ 2
  let B := Y1 ^ 2
  let C := 2 * Z1 ^ 2
  let D := a * A
  let E := (X1 + Y1) ^ 2 - A - B
  let G := D + B
  let F := G - C
  let H := D - B
  (E * F, G * H, E * H, F * G)

def twEdErr {R : Type*} [CommRing R] (a d X Y Z : R) : R :=
  (a * X ^ 2 + Y ^ 2) * Z ^ 2 - (Z ^ 4 + d * X ^ 2 * Y ^ 2)

/-- Hisil-Wong-Carter-Dawson (ASIACRYPT 2008, `dbl-2008-hwcd`) Extended Twisted Edwards Doubling:
    Exact `X3*Y3 = Z3*T3`, `CommRing` Curve Syzygy `E3 = 4*F^2*G^2*H^2*E1` & `c^4`-Homogeneity. -/
theorem extended_twisted_edwards_dbl_2008hwcd_syzygy {R : Type*} [CommRing R]
    (a d X1 Y1 Z1 c : R) :
    let (X3, Y3, T3, Z3) := dbl2008HWCD a X1 Y1 Z1
    let G := a * X1 ^ 2 + Y1 ^ 2
    let Fv := G - 2 * Z1 ^ 2
    let H := a * X1 ^ 2 - Y1 ^ 2
    (X3 * Y3 = Z3 * T3) ∧
    (twEdErr a d X3 Y3 Z3 = 4 * Fv ^ 2 * G ^ 2 * H ^ 2 * twEdErr a d X1 Y1 Z1) ∧
    dbl2008HWCD a (c * X1) (c * Y1) (c * Z1) = (c ^ 4 * X3, c ^ 4 * Y3, c ^ 4 * T3, c ^ 4 * Z3) := by
  unfold dbl2008HWCD twEdErr; dsimp only
  refine ⟨by ring, by ring, ?_⟩
  apply Prod.ext
  · ring
  · apply Prod.ext
    · ring
    · apply Prod.ext <;> ring

/-- Exact Affine Unified-Doubling Equivalence of `dbl-2008-hwcd` on `a*x^2 + y^2 = 1 + d*x^2*y^2`. -/
theorem extended_twisted_edwards_dbl_2008hwcd_affine {F : Type*} [Field F]
    (a d X1 Y1 Z1 : F) (hZ : Z1 ≠ 0)
    (hon : (a * X1 ^ 2 + Y1 ^ 2) * Z1 ^ 2 = Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2)
    (hG : a * X1 ^ 2 + Y1 ^ 2 ≠ 0) (hFv : a * X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2 ≠ 0) :
    let (X3, Y3, T3, Z3) := dbl2008HWCD a X1 Y1 Z1
    let x1 := X1 / Z1
    let y1 := Y1 / Z1
    let t := d * x1 ^ 2 * y1 ^ 2
    X3 / Z3 = (2 * x1 * y1) / (1 + t) ∧
    Y3 / Z3 = (y1 ^ 2 - a * x1 ^ 2) / (1 - t) ∧
    T3 / Z3 = (X3 / Z3) * (Y3 / Z3) := by
  unfold dbl2008HWCD; dsimp only
  set G := a * X1 ^ 2 + Y1 ^ 2
  set Fv := G - 2 * Z1 ^ 2
  have h1p : 1 + d * (X1 / Z1) ^ 2 * (Y1 / Z1) ^ 2 = G / Z1 ^ 2 := by
    dsimp only [G]; field_simp [hZ]; rw [← hon]; ring
  have h1m : 1 - d * (X1 / Z1) ^ 2 * (Y1 / Z1) ^ 2 = -Fv / Z1 ^ 2 := by
    dsimp only [Fv, G]; field_simp [hZ]
    calc Z1 ^ 4 - d * X1 ^ 2 * Y1 ^ 2 = 2 * Z1 ^ 4 - (Z1 ^ 4 + d * X1 ^ 2 * Y1 ^ 2) := by ring
      _ = 2 * Z1 ^ 4 - (a * X1 ^ 2 + Y1 ^ 2) * Z1 ^ 2 := by rw [← hon]
      _ = -(Z1 ^ 2 * (X1 ^ 2 * a + Y1 ^ 2 - Z1 ^ 2 * 2)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h1p]; field_simp [hZ, hG, hFv]; ring
  · rw [h1m]; field_simp [hZ, hG, hFv]; ring
  · field_simp [hG, hFv]

end B43A_2
