import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B42G_1

def montProjDbl {R : Type*} [CommRing R] (A B x y : R) : R × R × R :=
  let U := 3 * x ^ 2 + 2 * A * x + 1
  let V := 2 * B * y
  let W := B * U ^ 2 - (A + 2 * x) * V ^ 2
  (V * W, U * (x * V ^ 2 - W) - y * V ^ 3, V ^ 3)

def montProjAdd {R : Type*} [CommRing R] (A B x1 y1 x2 y2 : R) : R × R × R :=
  let H := x2 - x1
  let U := y2 - y1
  let W := B * U ^ 2 - (A + x1 + x2) * H ^ 2
  (H * W, U * (x1 * H ^ 2 - W) - y1 * H ^ 3, H ^ 3)

def montProjErr {R : Type*} [CommRing R] (A B X Y Z : R) : R :=
  B * Y ^ 2 * Z - (X ^ 3 + A * X ^ 2 * Z + X * Z ^ 2)

/-- General `(A, B)` Montgomery Projective `(X : Y : Z)` Doubling & Addition Exact `CommRing`
    Curve-Preservation Syzygies & Commutativity Theorem. -/
theorem montgomery_projective_xyz_syzygies {R : Type*} [CommRing R]
    (A B x1 y1 x2 y2 : R) :
    let (Xd, Yd, Zd) := montProjDbl A B x1 y1
    let (Xa, Ya, Za) := montProjAdd A B x1 y1 x2 y2
    let H := x2 - x1
    let W := B * (y2 - y1) ^ 2 - (A + x1 + x2) * H ^ 2
    let E1 := B * y1 ^ 2 - (x1 ^ 3 + A * x1 ^ 2 + x1)
    let E2 := B * y2 ^ 2 - (x2 ^ 3 + A * x2 ^ 2 + x2)
    (montProjErr A B Xd Yd Zd = (2 * B * y1) ^ 9 * E1) ∧
    (montProjErr A B Xa Ya Za = H ^ 6 * ((x2 * H ^ 2 - W) * E1 + (W - x1 * H ^ 2) * E2)) ∧
    (montProjAdd A B x2 y2 x1 y1 = (-Xa, -Ya, -Za)) := by
  unfold montProjDbl montProjAdd montProjErr; dsimp only
  refine ⟨by ring, by ring, ?_⟩
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

/-- Exact Affine Equivalence of Montgomery Projective `(X : Y : Z)` Doubling & Addition over ANY `Field F`. -/
theorem montgomery_projective_xyz_affine {F : Type*} [Field F]
    (A B x1 y1 x2 y2 : F) (h2 : (2 : F) ≠ 0) (hB : B ≠ 0) (hy1 : y1 ≠ 0) (hne : x2 ≠ x1) :
    let (Xd, Yd, Zd) := montProjDbl A B x1 y1
    let sd := (3 * x1 ^ 2 + 2 * A * x1 + 1) / (2 * B * y1)
    let xd := B * sd ^ 2 - A - 2 * x1
    let yd := sd * (x1 - xd) - y1
    let (Xa, Ya, Za) := montProjAdd A B x1 y1 x2 y2
    let sa := (y2 - y1) / (x2 - x1)
    let xa := B * sa ^ 2 - A - x1 - x2
    let ya := sa * (x1 - xa) - y1
    (Xd / Zd = xd ∧ Yd / Zd = yd) ∧ (Xa / Za = xa ∧ Ya / Za = ya) := by
  unfold montProjDbl montProjAdd; dsimp only
  have hH : x2 - x1 ≠ 0 := sub_ne_zero.mpr hne
  constructor
  · constructor
    · field_simp [h2, hB, hy1]; ring
    · field_simp [h2, hB, hy1]; ring
  · constructor
    · field_simp [hH]; ring
    · field_simp [hH]; ring

end B42G_1
