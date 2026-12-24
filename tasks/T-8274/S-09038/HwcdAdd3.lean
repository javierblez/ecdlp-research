import Mathlib.Tactic

/-!
# T-8274: HWCD 8M Unified Addition (`add-2008-hwcd-3`) Identity & Negation Completeness

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R362` for
Hisil–Wong–Carter–Dawson (ASIACRYPT 2008) 8M unified addition (`add-2008-hwcd-3`)
on `a = -1` extended twisted Edwards curves (`Y^2 - X^2 = Z^2 + d*T^2`, `X*Y = T*Z`, Ed25519):
1. `H3` — proves simultaneously over any commutative ring `R`:
   - exact `T`-invariant preservation `X3 * Y3 = T3 * Z3` unconditionally;
   - exact identity scaling `P + (0 : 1 : 1 : 0) = 4*Z1 • P` whenever `X1 * Y1 = T1 * Z1`;
   - exact negation cancellation `P + (-P) = (0 : Z3 : Z3 : 0) ~ O` whenever
     `Y1^2 - X1^2 = Z1^2 + d * T1^2`.
2. `hwcd_add3_comm` — exact coordinatewise commutativity `P1 + P2 = P2 + P1`.
3. `hwcd_add3_left_identity` — exact left identity `O + P = 4*Z1 • P`.
4. `hwcd_add3_bihomogeneous` — degree-`(2, 2)` projective homogeneity.
5. `hwcd_add3_curve_preservation` — exact extended curve equation preservation
   `Y3^2 - X3^2 = Z3^2 + d * T3^2` for any two points on `Y^2 - X^2 = Z^2 + d*T^2`
   with `X*Y = T*Z`.
-/

namespace ECDLP.R362

/-- HWCD 8M unified addition (`add-2008-hwcd-3`, `k = 2*d`) returning `(X3, Y3, Z3, T3)`. -/
def hwcdAdd3 {R : Type*} [CommRing R] (d X1 Y1 Z1 T1 X2 Y2 Z2 T2 : R) :
    R × R × R × R :=
  let A := (Y1 - X1) * (Y2 - X2)
  let B := (Y1 + X1) * (Y2 + X2)
  let C := 2 * d * T1 * T2
  let D := 2 * Z1 * Z2
  let E := B - A
  let F := D - C
  let G := D + C
  let H := B + A
  (E * F, G * H, F * G, E * H)

/-- **T-8274 target theorem `ECDLP.R362.H3`**: `add-2008-hwcd-3` preserves `X3 * Y3 = T3 * Z3`
unconditionally, maps `P + (0 : 1 : 1 : 0)` to `4 * Z1 • P`, and maps `P + (-P)` to
`(0 : Z3 : Z3 : 0) ~ O`. -/
theorem H3 {R : Type*} [CommRing R] (d X1 Y1 Z1 T1 X2 Y2 Z2 T2 : R)
    (hT1 : X1 * Y1 = T1 * Z1)
    (hC1 : Y1 ^ 2 - X1 ^ 2 = Z1 ^ 2 + d * T1 ^ 2) :
    let out := hwcdAdd3 d X1 Y1 Z1 T1 X2 Y2 Z2 T2
    let outId := hwcdAdd3 d X1 Y1 Z1 T1 0 1 1 0
    let outNeg := hwcdAdd3 d X1 Y1 Z1 T1 (-X1) Y1 Z1 (-T1)
    out.1 * out.2.1 = out.2.2.2 * out.2.2.1 ∧
    outId = (4 * Z1 * X1, 4 * Z1 * Y1, 4 * Z1 * Z1, 4 * Z1 * T1) ∧
    (outNeg.1 = 0 ∧ outNeg.2.1 = outNeg.2.2.1 ∧ outNeg.2.2.2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [hwcdAdd3]
    ring
  · dsimp only [hwcdAdd3]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · ring
    · ring
    · ring
    · linear_combination 4 * hT1
  · dsimp only [hwcdAdd3]
    ring
  · dsimp only [hwcdAdd3]
    linear_combination (4 * (Z1 ^ 2 - d * T1 ^ 2)) * hC1
  · dsimp only [hwcdAdd3]
    ring

/-- Exact coordinatewise commutativity of `add-2008-hwcd-3`. -/
theorem hwcd_add3_comm {R : Type*} [CommRing R] (d X1 Y1 Z1 T1 X2 Y2 Z2 T2 : R) :
    hwcdAdd3 d X1 Y1 Z1 T1 X2 Y2 Z2 T2 = hwcdAdd3 d X2 Y2 Z2 T2 X1 Y1 Z1 T1 := by
  dsimp only [hwcdAdd3]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring

/-- Exact left identity completeness `(0 : 1 : 1 : 0) + P = 4 * Z1 • P`. -/
theorem hwcd_add3_left_identity {R : Type*} [CommRing R] (d X1 Y1 Z1 T1 : R)
    (hT1 : X1 * Y1 = T1 * Z1) :
    hwcdAdd3 d 0 1 1 0 X1 Y1 Z1 T1 =
      (4 * Z1 * X1, 4 * Z1 * Y1, 4 * Z1 * Z1, 4 * Z1 * T1) := by
  dsimp only [hwcdAdd3]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · ring
  · ring
  · ring
  · linear_combination 4 * hT1

/-- Degree-`(2, 2)` bihomogeneity of `add-2008-hwcd-3` under projective rescaling. -/
theorem hwcd_add3_bihomogeneous {R : Type*} [CommRing R]
    (d lam1 lam2 X1 Y1 Z1 T1 X2 Y2 Z2 T2 : R) :
    let out := hwcdAdd3 d X1 Y1 Z1 T1 X2 Y2 Z2 T2
    hwcdAdd3 d (lam1 * X1) (lam1 * Y1) (lam1 * Z1) (lam1 * T1)
               (lam2 * X2) (lam2 * Y2) (lam2 * Z2) (lam2 * T2) =
      ((lam1 * lam2) ^ 2 * out.1,
       (lam1 * lam2) ^ 2 * out.2.1,
       (lam1 * lam2) ^ 2 * out.2.2.1,
       (lam1 * lam2) ^ 2 * out.2.2.2) := by
  dsimp only [hwcdAdd3]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring

/-- Exact curve preservation of `add-2008-hwcd-3`: for any two points on
`Y^2 - X^2 = Z^2 + d*T^2` with `X*Y = T*Z`, the output satisfies
`Y3^2 - X3^2 = Z3^2 + d*T3^2`. -/
theorem hwcd_add3_curve_preservation {R : Type*} [CommRing R]
    (d X1 Y1 Z1 T1 X2 Y2 Z2 T2 : R)
    (hT1 : X1 * Y1 = T1 * Z1) (hT2 : X2 * Y2 = T2 * Z2)
    (hC1 : Y1 ^ 2 - X1 ^ 2 = Z1 ^ 2 + d * T1 ^ 2)
    (hC2 : Y2 ^ 2 - X2 ^ 2 = Z2 ^ 2 + d * T2 ^ 2) :
    let out := hwcdAdd3 d X1 Y1 Z1 T1 X2 Y2 Z2 T2
    out.2.1 ^ 2 - out.1 ^ 2 = out.2.2.1 ^ 2 + d * out.2.2.2 ^ 2 := by
  dsimp only [hwcdAdd3]
  have hXY : (X1 * Y1) * (X2 * Y2) = (T1 * Z1) * (T2 * Z2) := by rw [hT1, hT2]
  -- Express directly in terms of P = X1*Y2 + Y1*X2, Q = Y1*Y2 + X1*X2, U = Z1*Z2, V = d*T1*T2
  let P : R := X1 * Y2 + Y1 * X2
  let Q : R := Y1 * Y2 + X1 * X2
  let U : R := Z1 * Z2
  let V : R := d * T1 * T2
  have hPQ_diff : Q ^ 2 - P ^ 2 = (Z1 ^ 2 + d * T1 ^ 2) * (Z2 ^ 2 + d * T2 ^ 2) := by
    dsimp only [P, Q]
    calc
      (Y1 * Y2 + X1 * X2) ^ 2 - (X1 * Y2 + Y1 * X2) ^ 2
          = (Y1 ^ 2 - X1 ^ 2) * (Y2 ^ 2 - X2 ^ 2) := by ring
      _ = (Z1 ^ 2 + d * T1 ^ 2) * (Z2 ^ 2 + d * T2 ^ 2) := by rw [hC1, hC2]
  have hPQ_prod : P * Q = X1 * Y1 * (Y2 ^ 2 + X2 ^ 2) + X2 * Y2 * (Y1 ^ 2 + X1 ^ 2) := by
    dsimp only [P, Q]; ring
  have hPQ_sq : (Y1 ^ 2 + X1 ^ 2) * (Y2 ^ 2 + X2 ^ 2) - (Q ^ 2 + P ^ 2) =
      -(4 * (X1 * Y1) * (X2 * Y2)) := by
    dsimp only [P, Q]; ring
  have hP2Q2 : P ^ 2 * Q ^ 2 =
      (X1 * Y1) ^ 2 * (Y2 ^ 2 + X2 ^ 2) ^ 2 +
      (X2 * Y2) ^ 2 * (Y1 ^ 2 + X1 ^ 2) ^ 2 +
      2 * (X1 * Y1) * (X2 * Y2) * (Y1 ^ 2 + X1 ^ 2) * (Y2 ^ 2 + X2 ^ 2) := by
    rw [← mul_pow, hPQ_prod]; ring
  have h1 : ((2 * Z1 * Z2 + 2 * d * T1 * T2) * ((Y1 + X1) * (Y2 + X2) + (Y1 - X1) * (Y2 - X2))) ^ 2 -
      (((Y1 + X1) * (Y2 + X2) - (Y1 - X1) * (Y2 - X2)) * (2 * Z1 * Z2 - 2 * d * T1 * T2)) ^ 2 -
      (((2 * Z1 * Z2 - 2 * d * T1 * T2) * (2 * Z1 * Z2 + 2 * d * T1 * T2)) ^ 2 +
        d * (((Y1 + X1) * (Y2 + X2) - (Y1 - X1) * (Y2 - X2)) *
             ((Y1 + X1) * (Y2 + X2) + (Y1 - X1) * (Y2 - X2))) ^ 2) =
      16 * ((U + V) ^ 2 * Q ^ 2 - (U - V) ^ 2 * P ^ 2 - (U ^ 2 - V ^ 2) ^ 2 - d * P ^ 2 * Q ^ 2) := by
    dsimp only [P, Q, U, V]; ring
  apply sub_eq_zero.mp
  rw [h1]
  have hcore : (U + V) ^ 2 * Q ^ 2 - (U - V) ^ 2 * P ^ 2 - (U ^ 2 - V ^ 2) ^ 2 - d * P ^ 2 * Q ^ 2 = 0 := by
    have hsplit : (U + V) ^ 2 * Q ^ 2 - (U - V) ^ 2 * P ^ 2 - (U ^ 2 - V ^ 2) ^ 2 - d * P ^ 2 * Q ^ 2 =
        (U ^ 2 + V ^ 2) * (Q ^ 2 - P ^ 2) + 2 * U * V * (Q ^ 2 + P ^ 2) - (U ^ 2 - V ^ 2) ^ 2 - d * P ^ 2 * Q ^ 2 := by
      ring
    rw [hsplit]
    have hQP_sum : Q ^ 2 + P ^ 2 = (Y1 ^ 2 + X1 ^ 2) * (Y2 ^ 2 + X2 ^ 2) + 4 * (T1 * Z1) * (T2 * Z2) := by
      linear_combination -hPQ_sq + 4 * hXY
    have hP2Q2' : P ^ 2 * Q ^ 2 =
        (T1 * Z1) ^ 2 * (Y2 ^ 2 + X2 ^ 2) ^ 2 +
        (T2 * Z2) ^ 2 * (Y1 ^ 2 + X1 ^ 2) ^ 2 +
        2 * (T1 * Z1) * (T2 * Z2) * (Y1 ^ 2 + X1 ^ 2) * (Y2 ^ 2 + X2 ^ 2) := by
      rw [hP2Q2, hT1, hT2]
    have hS1 : (Y1 ^ 2 + X1 ^ 2) ^ 2 = (Z1 ^ 2 + d * T1 ^ 2) ^ 2 + 4 * (T1 * Z1) ^ 2 := by
      calc
        (Y1 ^ 2 + X1 ^ 2) ^ 2 = (Y1 ^ 2 - X1 ^ 2) ^ 2 + 4 * (X1 * Y1) ^ 2 := by ring
        _ = (Z1 ^ 2 + d * T1 ^ 2) ^ 2 + 4 * (T1 * Z1) ^ 2 := by rw [hC1, hT1]
    have hS2 : (Y2 ^ 2 + X2 ^ 2) ^ 2 = (Z2 ^ 2 + d * T2 ^ 2) ^ 2 + 4 * (T2 * Z2) ^ 2 := by
      calc
        (Y2 ^ 2 + X2 ^ 2) ^ 2 = (Y2 ^ 2 - X2 ^ 2) ^ 2 + 4 * (X2 * Y2) ^ 2 := by ring
        _ = (Z2 ^ 2 + d * T2 ^ 2) ^ 2 + 4 * (T2 * Z2) ^ 2 := by rw [hC2, hT2]
    rw [hPQ_diff, hQP_sum, mul_assoc d, hP2Q2', hS1, hS2]
    dsimp only [U, V]
    ring
  rw [hcore, mul_zero]

end ECDLP.R362
