import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B30E_2

/-- BBJLP (2008) `dbl-2008-bbjlp` (`3M + 4S`, `d`-free projective Twisted Edwards doubling). -/
def teProjDbl {R : Type*} [CommRing R] (a : R) (P : R × R × R) : R × R × R :=
  let (X, Y, Z) := P
  let B := (X + Y) ^ 2
  let C := X ^ 2
  let D := Y ^ 2
  let E := a * C
  let F_ := E + D
  let H := Z ^ 2
  let J := F_ - 2 * H
  ((B - C - D) * J, F_ * (E - D), F_ * J)

/-- BBJLP (2008) `add-2008-bbjlp` (`10M + 1S`, projective Twisted Edwards addition). -/
def teProjAdd {R : Type*} [CommRing R] (a d : R) (P Q : R × R × R) : R × R × R :=
  let (X1, Y1, Z1) := P
  let (X2, Y2, Z2) := Q
  let A := Z1 * Z2
  let B := A ^ 2
  let C := X1 * X2
  let D := Y1 * Y2
  let E := d * C * D
  let F_ := B - E
  let G := B + E
  (A * F_ * ((X1 + Y1) * (X2 + Y2) - C - D),
   A * G * (D - a * C),
   F_ * G)

/-- Bernstein-Birkner-Joye-Lange-Peters (AFRICACRYPT 2008) Projective Twisted Edwards `dbl-2008-bbjlp`
    & `add-2008-bbjlp` Affine Equivalence, Commutativity, Identity & Scaling Homogeneity Theorem. -/
theorem bbjlp_twisted_edwards_proj_dbl_and_add {F : Type*} [Field F]
    (a d l1 l2 X1 Y1 Z1 X2 Y2 Z2 : F)
    (hz1 : Z1 ≠ 0) (hf : a * X1 ^ 2 + Y1 ^ 2 ≠ 0) (hj : a * X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2 ≠ 0) :
    let (Xd, Yd, Zd) := teProjDbl a (X1, Y1, Z1)
    let x1 := X1 / Z1
    let y1 := Y1 / Z1
    ((Xd / Zd, Yd / Zd) =
      (2 * x1 * y1 / (a * x1 ^ 2 + y1 ^ 2), (y1 ^ 2 - a * x1 ^ 2) / (2 - a * x1 ^ 2 - y1 ^ 2))) ∧
    (teProjDbl a (l1 * X1, l1 * Y1, l1 * Z1) = (l1 ^ 4 * Xd, l1 ^ 4 * Yd, l1 ^ 4 * Zd)) ∧
    (teProjAdd a d (X1, Y1, Z1) (X2, Y2, Z2) = teProjAdd a d (X2, Y2, Z2) (X1, Y1, Z1)) ∧
    (teProjAdd a d (0, 1, 1) (X1, Y1, Z1) = (Z1 ^ 3 * X1, Z1 ^ 3 * Y1, Z1 ^ 4)) ∧
    (let (Xa, Ya, Za) := teProjAdd a d (X1, Y1, Z1) (X2, Y2, Z2)
     teProjAdd a d (l1 * X1, l1 * Y1, l1 * Z1) (l2 * X2, l2 * Y2, l2 * Z2) =
       ((l1 * l2) ^ 4 * Xa, (l1 * l2) ^ 4 * Ya, (l1 * l2) ^ 4 * Za)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold teProjDbl; dsimp only
    have hden1 : a * (X1 / Z1) ^ 2 + (Y1 / Z1) ^ 2 = (a * X1 ^ 2 + Y1 ^ 2) / Z1 ^ 2 := by
      field_simp [hz1]
    have hden2 : 2 - a * (X1 / Z1) ^ 2 - (Y1 / Z1) ^ 2 = -(a * X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2) / Z1 ^ 2 := by
      field_simp [hz1]; ring
    rw [hden1, hden2]
    set Fv := a * X1 ^ 2 + Y1 ^ 2
    set Jv := a * X1 ^ 2 + Y1 ^ 2 - 2 * Z1 ^ 2
    have hFv : Fv ≠ 0 := hf
    have hJv : Jv ≠ 0 := hj
    apply Prod.ext
    · field_simp [hz1, hFv, hJv]; ring
    · field_simp [hz1, hFv, hJv]; ring
  · unfold teProjDbl; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · unfold teProjAdd; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · unfold teProjAdd; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · unfold teProjAdd; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

end B30E_2
