import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B54E_1

def xDBL {R : Type*} [CommRing R] (A X1 Z1 : R) : R × R :=
  ((X1 ^ 2 - Z1 ^ 2) ^ 2, 4 * X1 * Z1 * (X1 ^ 2 + A * X1 * Z1 + Z1 ^ 2))

def xTPL {R : Type*} [CommRing R] (A X1 Z1 : R) : R × R :=
  (X1 * (X1 ^ 4 - 6 * X1 ^ 2 * Z1 ^ 2 - 4 * A * X1 * Z1 ^ 3 - 3 * Z1 ^ 4) ^ 2,
   Z1 * (3 * X1 ^ 4 + 4 * A * X1 ^ 3 * Z1 + 6 * X1 ^ 2 * Z1 ^ 2 - Z1 ^ 4) ^ 2)

def xQNT {R : Type*} [CommRing R] (A X1 Z1 : R) : R × R :=
  let (X2, Z2) := xDBL A X1 Z1
  let (X3, Z3) := xTPL A X1 Z1
  (Z1 * (X3 * X2 - Z3 * Z2) ^ 2, X1 * (X3 * Z2 - Z3 * X2) ^ 2)

/-- Montgomery `x`-Only Projective Quintupling `xQNT` (`[5]P = xADD(xTPL(P), xDBL(P), P)`):
    Exact `(X1 ↔ Z1)` Inversion Duality & Degree-27 Projective Homogeneity over ANY `CommRing R`. -/
theorem montgomery_xonly_xqnt_duality_and_homog {R : Type*} [CommRing R]
    (A X1 Z1 c : R) :
    let (X5, Z5) := xQNT A X1 Z1
    xQNT A Z1 X1 = (Z5, X5) ∧
    xQNT A (c * X1) (c * Z1) = (c ^ 27 * X5, c ^ 27 * Z5) := by
  have hdbl_sym : xDBL A Z1 X1 = xDBL A X1 Z1 := by
    unfold xDBL; apply Prod.ext <;> ring
  have htpl_sym : xTPL A Z1 X1 = ((xTPL A X1 Z1).2, (xTPL A X1 Z1).1) := by
    unfold xTPL; apply Prod.ext <;> ring
  have hdbl_hom : xDBL A (c * X1) (c * Z1) = (c ^ 4 * (xDBL A X1 Z1).1, c ^ 4 * (xDBL A X1 Z1).2) := by
    unfold xDBL; apply Prod.ext <;> ring
  have htpl_hom : xTPL A (c * X1) (c * Z1) = (c ^ 9 * (xTPL A X1 Z1).1, c ^ 9 * (xTPL A X1 Z1).2) := by
    unfold xTPL; apply Prod.ext <;> ring
  unfold xQNT; dsimp only
  constructor
  · rw [hdbl_sym, htpl_sym]; dsimp only
    apply Prod.ext <;> ring
  · rw [hdbl_hom, htpl_hom]; dsimp only
    apply Prod.ext <;> ring

/-- Exact Affine Differential Quintupling Law `X5/Z5 = (x3*x2 - 1)^2 / (x1 * (x3 - x2)^2)` over ANY `Field F`. -/
theorem montgomery_xonly_xqnt_affine {F : Type*} [Field F]
    (A X1 Z1 : F) (hX1 : X1 ≠ 0) (hZ1 : Z1 ≠ 0)
    (hZ2 : (xDBL A X1 Z1).2 ≠ 0) (hZ3 : (xTPL A X1 Z1).2 ≠ 0)
    (hdiff : (xTPL A X1 Z1).1 * (xDBL A X1 Z1).2 - (xTPL A X1 Z1).2 * (xDBL A X1 Z1).1 ≠ 0) :
    let (X2, Z2) := xDBL A X1 Z1
    let (X3, Z3) := xTPL A X1 Z1
    let (X5, Z5) := xQNT A X1 Z1
    let x1 := X1 / Z1; let x2 := X2 / Z2; let x3 := X3 / Z3
    X5 / Z5 = (x3 * x2 - 1) ^ 2 / (x1 * (x3 - x2) ^ 2) := by
  unfold xQNT; dsimp only
  set X2 := (xDBL A X1 Z1).1; set Z2 := (xDBL A X1 Z1).2
  set X3 := (xTPL A X1 Z1).1; set Z3 := (xTPL A X1 Z1).2
  have hx32 : X3 / Z3 - X2 / Z2 = (X3 * Z2 - Z3 * X2) / (Z3 * Z2) := by
    field_simp [hZ2, hZ3]
  rw [hx32]
  field_simp [hX1, hZ1, hZ2, hZ3, hdiff]

end B54E_1
