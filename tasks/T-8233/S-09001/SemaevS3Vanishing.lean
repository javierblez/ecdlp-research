import Mathlib.Tactic

/-!
# T-8233 companion: vanishing of Semaev `f_3` on group-law triples

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R360`
proving `ECDLP.R360.H2`: for points `(x1,y1)`, `(x2,y2)` on
`y^2 = x^3 + a*x + b`, the cleared-denominator sum abscissa
`N_+ = (y2 - y1)^2 - (x1 + x2)*(x2 - x1)^2` is an exact root of the cleared
`f_3` quadratic in the third coordinate.  The companion theorems prove the
difference abscissa `N_-` is the second root and record the Vieta sum/product.
-/

namespace ECDLP.R360

/-- Semaev's general 3rd summation polynomial for `E_{a,b}`. -/
def semaev3 {R : Type*} [CommRing R] (a b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 -
    2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3 +
    ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2))

/-- **T-8233 target theorem `ECDLP.R360.H2`**: the cleared-denominator sum
abscissa `N_+` is an exact root of the cleared `f_3` quadratic. -/
theorem H2 {R : Type*} [CommRing R] (a b x1 y1 x2 y2 : R)
    (hE1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hE2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    let Nplus : R := (y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2
    Nplus ^ 2 - 2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * Nplus +
      (x2 - x1) ^ 2 * ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)) = 0 := by
  intro Nplus
  let P : R := (x1 + x2) * (x1 * x2 + a) + 2 * b
  let Q : R := (x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)
  let B : R := (x2 - x1) ^ 2
  have hP : Nplus = P - 2 * y1 * y2 := by
    dsimp only [Nplus, P]
    linear_combination hE1 + hE2
  have hBase : P ^ 2 - 4 * (x1 ^ 3 + a * x1 + b) * (x2 ^ 3 + a * x2 + b) - B * Q = 0 := by
    dsimp only [P, B, Q]
    ring
  change Nplus ^ 2 - 2 * P * Nplus + B * Q = 0
  rw [hP]
  have hred : (P - 2 * y1 * y2) ^ 2 - 2 * P * (P - 2 * y1 * y2) + B * Q =
      -P ^ 2 + 4 * y1 ^ 2 * y2 ^ 2 + B * Q := by ring
  rw [hred, hE1, hE2]
  linear_combination -hBase

/-- The cleared-denominator difference abscissa `N_-` is the second root of
the same cleared `f_3` quadratic. -/
theorem H2_Nminus {R : Type*} [CommRing R] (a b x1 y1 x2 y2 : R)
    (hE1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hE2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    let Nminus : R := (y2 + y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2
    Nminus ^ 2 - 2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * Nminus +
      (x2 - x1) ^ 2 * ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)) = 0 := by
  intro Nminus
  let P : R := (x1 + x2) * (x1 * x2 + a) + 2 * b
  let Q : R := (x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)
  let B : R := (x2 - x1) ^ 2
  have hP : Nminus = P + 2 * y1 * y2 := by
    dsimp only [Nminus, P]
    linear_combination hE1 + hE2
  have hBase : P ^ 2 - 4 * (x1 ^ 3 + a * x1 + b) * (x2 ^ 3 + a * x2 + b) - B * Q = 0 := by
    dsimp only [P, B, Q]
    ring
  change Nminus ^ 2 - 2 * P * Nminus + B * Q = 0
  rw [hP]
  have hred : (P + 2 * y1 * y2) ^ 2 - 2 * P * (P + 2 * y1 * y2) + B * Q =
      -P ^ 2 + 4 * y1 ^ 2 * y2 ^ 2 + B * Q := by ring
  rw [hred, hE1, hE2]
  linear_combination -hBase

/-- Vieta sum and product of the two cleared-denominator roots `N_+` and `N_-`. -/
theorem root_pair_vieta {R : Type*} [CommRing R] (a b x1 y1 x2 y2 : R)
    (hE1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hE2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    let Nplus : R := (y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2
    let Nminus : R := (y2 + y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2
    Nplus + Nminus = 2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) ∧
    Nplus * Nminus = (x2 - x1) ^ 2 * ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)) := by
  intro Nplus Nminus
  constructor
  · dsimp only [Nplus, Nminus]
    linear_combination 2 * hE1 + 2 * hE2
  · have hsym : Nplus * Nminus =
        (y2 ^ 2 + y1 ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) ^ 2 - 4 * y1 ^ 2 * y2 ^ 2 := by
      dsimp only [Nplus, Nminus]
      ring
    rw [hsym, hE1, hE2]
    ring

end ECDLP.R360
