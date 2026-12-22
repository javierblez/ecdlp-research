import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B50A_2

def maddHWCD3 {R : Type*} [CommRing R] (d X1 Y1 Z1 T1 x2 y2 : R) : R × R × R × R :=
  let A := (Y1 - X1) * (y2 - x2)
  let B := (Y1 + X1) * (y2 + x2)
  let C := 2 * d * T1 * (x2 * y2)
  let D := 2 * Z1
  let Ev := B - A
  let Fv := D - C
  let Gv := D + C
  let Hv := B + A
  (Ev * Fv, Gv * Hv, Fv * Gv, Ev * Hv)

/-- HWCD (ASIACRYPT 2008) `Ed25519` (`a = -1`) Extended Mixed Addition `madd-2008-hwcd-3` (`7M`):
    Segre Invariant `X3*Y3 = Z3*T3`, Scaling Homogeneity & Exact `CommRing` Extended Curve Closure. -/
theorem ed25519_madd_hwcd3_closure {R : Type*} [CommRing R]
    (d X1 Y1 Z1 T1 x2 y2 c : R)
    (hseg : X1 * Y1 = Z1 * T1)
    (h1 : -X1 ^ 2 + Y1 ^ 2 = Z1 ^ 2 + d * T1 ^ 2)
    (h2 : -x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2) :
    let (X3, Y3, Z3, T3) := maddHWCD3 d X1 Y1 Z1 T1 x2 y2
    (X3 * Y3 = Z3 * T3) ∧
    maddHWCD3 d (c * X1) (c * Y1) (c * Z1) (c * T1) x2 y2 = (c ^ 2 * X3, c ^ 2 * Y3, c ^ 2 * Z3, c ^ 2 * T3) ∧
    (-X3 ^ 2 + Y3 ^ 2 = Z3 ^ 2 + d * T3 ^ 2) := by
  unfold maddHWCD3; dsimp only
  refine ⟨by ring, ?_, ?_⟩
  · apply Prod.ext; · ring
    apply Prod.ext; · ring
    apply Prod.ext <;> ring
  · set Ev := (Y1 + X1) * (y2 + x2) - (Y1 - X1) * (y2 - x2)
    set Hv := (Y1 + X1) * (y2 + x2) + (Y1 - X1) * (y2 - x2)
    set Fv := 2 * Z1 - 2 * d * T1 * (x2 * y2)
    set Gv := 2 * Z1 + 2 * d * T1 * (x2 * y2)
    set U := X1 * y2 + Y1 * x2
    set V := Y1 * y2 + X1 * x2
    set K := d * T1 * x2 * y2
    set S1 := -X1 ^ 2 + Y1 ^ 2
    set S2 := -x2 ^ 2 + y2 ^ 2
    have hfactor : -(Ev * Fv) ^ 2 + (Gv * Hv) ^ 2 - ((Fv * Gv) ^ 2 + d * (Ev * Hv) ^ 2) =
        16 * (-U ^ 2 * (Z1 - K) ^ 2 + V ^ 2 * (Z1 + K) ^ 2 - (Z1 - K) ^ 2 * (Z1 + K) ^ 2 - d * U ^ 2 * V ^ 2) := by
      dsimp only [Ev, Hv, Fv, Gv, U, V, K]; ring
    have hZK : Z1 * K = d * (X1 * Y1) * x2 * y2 := by
      dsimp only [K]
      calc Z1 * (d * T1 * x2 * y2) = d * (Z1 * T1) * x2 * y2 := by ring
        _ = d * (X1 * Y1) * x2 * y2 := by rw [← hseg]
    have hstep1 : -U ^ 2 * (Z1 - K) ^ 2 + V ^ 2 * (Z1 + K) ^ 2 - (Z1 - K) ^ 2 * (Z1 + K) ^ 2 - d * U ^ 2 * V ^ 2 =
        (Z1 ^ 2 + K ^ 2) * (V ^ 2 - U ^ 2) - (Z1 ^ 2 - K ^ 2) ^ 2 + 2 * (Z1 * K) * (U ^ 2 + V ^ 2) - d * U ^ 2 * V ^ 2 := by
      ring
    have hstep2 : (Z1 ^ 2 + K ^ 2) * (V ^ 2 - U ^ 2) - (Z1 ^ 2 - K ^ 2) ^ 2 +
        2 * (d * (X1 * Y1) * x2 * y2) * (U ^ 2 + V ^ 2) - d * U ^ 2 * V ^ 2 =
        (Z1 ^ 2 + K ^ 2) * (S1 * S2) - (Z1 ^ 2 - K ^ 2) ^ 2 -
        d * (S1 ^ 2 * x2 ^ 2 * y2 ^ 2 + S2 ^ 2 * (X1 * Y1) ^ 2) := by
      dsimp only [S1, S2, U, V]; ring
    have hstep3 : (Z1 ^ 2 + K ^ 2) * ((Z1 ^ 2 + d * T1 ^ 2) * (1 + d * x2 ^ 2 * y2 ^ 2)) - (Z1 ^ 2 - K ^ 2) ^ 2 -
        d * ((Z1 ^ 2 + d * T1 ^ 2) ^ 2 * x2 ^ 2 * y2 ^ 2 + (1 + d * x2 ^ 2 * y2 ^ 2) ^ 2 * (Z1 * T1) ^ 2) = 0 := by
      dsimp only [K]; ring
    have hdiff0 : -(Ev * Fv) ^ 2 + (Gv * Hv) ^ 2 - ((Fv * Gv) ^ 2 + d * (Ev * Hv) ^ 2) = 0 := by
      rw [hfactor, hstep1, hZK, hstep2, h1, h2, hseg, hstep3, mul_zero]
    exact sub_eq_zero.mp hdiff0

/-- Exact Affine Unified `Ed25519` (`a = -1`) Addition Equivalence of `madd-2008-hwcd-3` over ANY `Field F` (`2 ≠ 0`). -/
theorem ed25519_madd_hwcd3_affine {F : Type*} [Field F]
    (d X1 Y1 Z1 T1 x2 y2 : F) (h2 : (2 : F) ≠ 0) (hZ : Z1 ≠ 0)
    (hseg : X1 * Y1 = Z1 * T1)
    (hF : Z1 - d * T1 * (x2 * y2) ≠ 0) (hG : Z1 + d * T1 * (x2 * y2) ≠ 0) :
    let (X3, Y3, Z3, _) := maddHWCD3 d X1 Y1 Z1 T1 x2 y2
    let x1 := X1 / Z1; let y1 := Y1 / Z1
    X3 / Z3 = (x1 * y2 + y1 * x2) / (1 + d * x1 * x2 * y1 * y2) ∧
    Y3 / Z3 = (y1 * y2 + x1 * x2) / (1 - d * x1 * x2 * y1 * y2) := by
  unfold maddHWCD3; dsimp only
  have hT : T1 = X1 * Y1 / Z1 := by rw [eq_div_iff hZ, mul_comm T1 Z1, hseg]
  have hF2 : 2 * Z1 - 2 * d * T1 * (x2 * y2) ≠ 0 := by
    rw [show 2 * Z1 - 2 * d * T1 * (x2 * y2) = 2 * (Z1 - d * T1 * (x2 * y2)) by ring]
    exact mul_ne_zero h2 hF
  have hG2 : 2 * Z1 + 2 * d * T1 * (x2 * y2) ≠ 0 := by
    rw [show 2 * Z1 + 2 * d * T1 * (x2 * y2) = 2 * (Z1 + d * T1 * (x2 * y2)) by ring]
    exact mul_ne_zero h2 hG
  have hd1 : 1 + d * (X1 / Z1) * x2 * (Y1 / Z1) * y2 = (Z1 + d * T1 * (x2 * y2)) / Z1 := by
    rw [hT]; field_simp [hZ]
  have hd2 : 1 - d * (X1 / Z1) * x2 * (Y1 / Z1) * y2 = (Z1 - d * T1 * (x2 * y2)) / Z1 := by
    rw [hT]; field_simp [hZ]
  constructor
  · have hrhs : (X1 / Z1 * y2 + Y1 / Z1 * x2) / (1 + d * (X1 / Z1) * x2 * (Y1 / Z1) * y2) =
        (X1 * y2 + Y1 * x2) / (Z1 + d * T1 * (x2 * y2)) := by
      rw [hd1]; field_simp [hZ, hG]
    rw [hrhs, div_eq_div_iff (mul_ne_zero hF2 hG2) hG]; ring
  · have hrhs : (Y1 / Z1 * y2 + X1 / Z1 * x2) / (1 - d * (X1 / Z1) * x2 * (Y1 / Z1) * y2) =
        (Y1 * y2 + X1 * x2) / (Z1 - d * T1 * (x2 * y2)) := by
      rw [hd2]; field_simp [hZ, hF]
    rw [hrhs, div_eq_div_iff (mul_ne_zero hF2 hG2) hF]; ring

end B50A_2
