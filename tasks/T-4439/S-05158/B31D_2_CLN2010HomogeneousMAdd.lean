import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B31D_2

def clnMAdd {R : Type*} [CommRing R] (P : R × R × R) (Q : R × R) : R × R × R :=
  let (X1, Y1, Z1) := P
  let (x2, y2) := Q
  let theta := Y1 - y2 * Z1
  let lam := X1 - x2 * Z1
  let A := theta ^ 2 * Z1 + lam ^ 3 - 2 * X1 * lam ^ 2
  (lam * A, theta * (X1 * lam ^ 2 - A) - Y1 * lam ^ 3, Z1 * lam ^ 3)

def clnChordLine {R : Type*} [CommRing R] (P : R × R × R) (Q : R × R) (x y : R) : R :=
  let (X1, Y1, Z1) := P
  let (x2, y2) := Q
  let theta := Y1 - y2 * Z1
  let lam := X1 - x2 * Z1
  theta * x - lam * y + (lam * y2 - theta * x2)

def j0Add {F : Type*} [Field F] (P Q : F × F) : F × F :=
  let s := (Q.2 - P.2) / (Q.1 - P.1)
  let x3 := s ^ 2 - P.1 - Q.1
  (x3, s * (P.1 - x3) - P.2)

/-- Costello-Lange-Naehrig (2010) Homogeneous Projective `j = 0` Miller Mixed Addition (`Z2 = 1`)
    & Chord Line Divisor Vanishing Theorem over ANY `Field F`. -/
theorem cln2010_homogeneous_j0_madd_and_chord {F : Type*} [Field F]
    (b l β X1 Y1 Z1 x2 y2 : F) (hZ1 : Z1 ≠ 0) (hlam : X1 - x2 * Z1 ≠ 0)
    (hon1 : Y1 ^ 2 * Z1 = X1 ^ 3 + b * Z1 ^ 3) (hon2 : y2 ^ 2 = x2 ^ 3 + b)
    (hβ3 : β ^ 3 = 1) :
    let (X3, Y3, Z3) := clnMAdd (X1, Y1, Z1) (x2, y2)
    (Y3 ^ 2 * Z3 = X3 ^ 3 + b * Z3 ^ 3) ∧
    ((X3 / Z3, Y3 / Z3) = j0Add (X1 / Z1, Y1 / Z1) (x2, y2)) ∧
    (clnChordLine (X1, Y1, Z1) (x2, y2) (X1 / Z1) (Y1 / Z1) = 0 ∧
      clnChordLine (X1, Y1, Z1) (x2, y2) x2 y2 = 0 ∧
      clnChordLine (X1, Y1, Z1) (x2, y2) (X3 / Z3) (-Y3 / Z3) = 0) ∧
    (clnMAdd (l * X1, l * Y1, l * Z1) (x2, y2) = (l ^ 4 * X3, l ^ 4 * Y3, l ^ 4 * Z3)) ∧
    (clnMAdd (β * X1, Y1, Z1) (β * x2, y2) = (β * X3, Y3, Z3)) := by
  dsimp only
  have hdx : x2 - X1 / Z1 ≠ 0 := by
    intro h0
    apply hlam
    have := congrArg (fun t => -t * Z1) h0
    field_simp [hZ1] at this
    calc X1 - x2 * Z1 = -(x2 * Z1 - X1) := by ring
      _ = -(Z1 * 0) := this
      _ = 0 := by ring
  have haff : (clnMAdd (X1, Y1, Z1) (x2, y2)).1 / (clnMAdd (X1, Y1, Z1) (x2, y2)).2.2 =
      (j0Add (X1 / Z1, Y1 / Z1) (x2, y2)).1 ∧
      (clnMAdd (X1, Y1, Z1) (x2, y2)).2.1 / (clnMAdd (X1, Y1, Z1) (x2, y2)).2.2 =
      (j0Add (X1 / Z1, Y1 / Z1) (x2, y2)).2 := by
    unfold clnMAdd j0Add; dsimp only
    have hdx_eq : x2 - X1 / Z1 = -(X1 - x2 * Z1) / Z1 := by field_simp [hZ1]; ring
    rw [hdx_eq]
    set lm := X1 - x2 * Z1
    have hlm : lm ≠ 0 := hlam
    constructor
    · field_simp [hZ1, hlm]; dsimp only [lm]; ring
    · field_simp [hZ1, hlm]; dsimp only [lm]; ring
  refine ⟨?_, Prod.ext haff.1 haff.2, ⟨?_, by unfold clnChordLine; ring, ?_⟩, ?_, ?_⟩
  · set X3 := (clnMAdd (X1, Y1, Z1) (x2, y2)).1
    set Y3 := (clnMAdd (X1, Y1, Z1) (x2, y2)).2.1
    set Z3 := (clnMAdd (X1, Y1, Z1) (x2, y2)).2.2
    have hZ3 : Z3 ≠ 0 := mul_ne_zero hZ1 (pow_ne_zero 3 hlam)
    set x1 := X1 / Z1
    set y1 := Y1 / Z1
    have hy1 : y1 ^ 2 = x1 ^ 3 + b := by
      dsimp only [x1, y1]; field_simp [hZ1]
      rw [hon1]; ring
    have hy1_3 : y1 ^ 3 = y1 * (x1 ^ 3 + b) := by calc y1 ^ 3 = y1 * y1 ^ 2 := by ring
      _ = y1 * (x1 ^ 3 + b) := by rw [hy1]
    have hy1_4 : y1 ^ 4 = (x1 ^ 3 + b) ^ 2 := by calc y1 ^ 4 = (y1 ^ 2) ^ 2 := by ring
      _ = _ := by rw [hy1]
    have hy1_5 : y1 ^ 5 = y1 * (x1 ^ 3 + b) ^ 2 := by calc y1 ^ 5 = y1 * y1 ^ 4 := by ring
      _ = _ := by rw [hy1_4]
    have hy1_6 : y1 ^ 6 = (x1 ^ 3 + b) ^ 3 := by calc y1 ^ 6 = (y1 ^ 2) ^ 3 := by ring
      _ = _ := by rw [hy1]
    have hy2_3 : y2 ^ 3 = y2 * (x2 ^ 3 + b) := by calc y2 ^ 3 = y2 * y2 ^ 2 := by ring
      _ = y2 * (x2 ^ 3 + b) := by rw [hon2]
    have hy2_4 : y2 ^ 4 = (x2 ^ 3 + b) ^ 2 := by calc y2 ^ 4 = (y2 ^ 2) ^ 2 := by ring
      _ = _ := by rw [hon2]
    have hy2_5 : y2 ^ 5 = y2 * (x2 ^ 3 + b) ^ 2 := by calc y2 ^ 5 = y2 * y2 ^ 4 := by ring
      _ = _ := by rw [hy2_4]
    have hy2_6 : y2 ^ 6 = (x2 ^ 3 + b) ^ 3 := by calc y2 ^ 6 = (y2 ^ 2) ^ 3 := by ring
      _ = _ := by rw [hon2]
    have haff_on : (j0Add (x1, y1) (x2, y2)).2 ^ 2 = (j0Add (x1, y1) (x2, y2)).1 ^ 3 + b := by
      unfold j0Add; dsimp only
      set dx := x2 - x1
      have hdx' : dx ≠ 0 := hdx
      field_simp [hdx']
      dsimp only [dx]
      ring_nf
      simp only [hy1, hy1_3, hy1_4, hy1_5, hy1_6, hon2, hy2_3, hy2_4, hy2_5, hy2_6]
      ring
    have h1 : (Y3 / Z3) ^ 2 = (X3 / Z3) ^ 3 + b := by rw [haff.1, haff.2]; exact haff_on
    field_simp [hZ3] at h1
    rw [h1]; ring
  · unfold clnChordLine; dsimp only
    field_simp [hZ1]; ring
  · unfold clnChordLine clnMAdd; dsimp only
    set lm := X1 - x2 * Z1
    have hlm : lm ≠ 0 := hlam
    field_simp [hZ1, hlm]; dsimp only [lm]; ring
  · unfold clnMAdd; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · unfold clnMAdd; dsimp only
    have hβ4 : β ^ 4 = β := by calc β ^ 4 = β ^ 3 * β := by ring
      _ = 1 * β := by rw [hβ3]
      _ = β := by ring
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ring_nf; simp only [hβ4]; ring
    · ring_nf; simp only [hβ3]; ring
    · ring_nf; simp only [hβ3]; ring

end B31D_2
