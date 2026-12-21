import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B29A_1

def phi1728 {R : Type*} [CommRing R] (i : R) (P : R × R) : R × R := (-P.1, i * P.2)

def wAdd {F : Type*} [Field F] (P Q : F × F) : F × F :=
  let lam := (Q.2 - P.2) / (Q.1 - P.1)
  let x3 := lam ^ 2 - P.1 - Q.1
  (x3, lam * (P.1 - x3) - P.2)

/-- `j = 1728` (`y^2 = x^3 + a*x`, `CM D = -4`) Endomorphism `φ(x, y) = (-x, i*y)`, Affine Addition
    Equivariance, and 4-Quartic-Twist Conservation & Product `= #E(F_{p^4})` Theorem. -/
theorem j1728_cm_endo_and_quartic_twists {F R : Type*} [Field F] [CommRing R]
    (a i x1 y1 x2 y2 : F) (hi : i ^ 2 = -1)
    (hon : y1 ^ 2 = x1 ^ 3 + a * x1) (hx : x2 - x1 ≠ 0)
    (p t y : R) (hcm : 4 * p = t ^ 2 + 4 * y ^ 2) :
    let P := (x1, y1)
    let Q := (x2, y2)
    let N0 := p + 1 - t
    let N1 := p + 1 + t
    let N2 := p + 1 - 2 * y
    let N3 := p + 1 + 2 * y
    ((phi1728 i P).2 ^ 2 = (phi1728 i P).1 ^ 3 + a * (phi1728 i P).1) ∧
    (phi1728 i (phi1728 i P) = (x1, -y1)) ∧
    (wAdd (phi1728 i P) (phi1728 i Q) = phi1728 i (wAdd P Q)) ∧
    (N0 + N1 + N2 + N3 = 4 * (p + 1)) ∧
    (t ^ 2 + (-t) ^ 2 + (2 * y) ^ 2 + (-2 * y) ^ 2 = 8 * p) ∧
    (N0 * N1 * N2 * N3 = p ^ 4 + 1 - ((t ^ 2 - 2 * p) ^ 2 - 2 * p ^ 2)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, by ring, ?_, ?_⟩
  · unfold phi1728; dsimp only
    calc (i * y1) ^ 2 = i ^ 2 * y1 ^ 2 := by ring
      _ = (-1) * (x1 ^ 3 + a * x1) := by rw [hi, hon]
      _ = (-x1) ^ 3 + a * (-x1) := by ring
  · unfold phi1728; dsimp only
    apply Prod.ext
    · ring
    · calc i * (i * y1) = i ^ 2 * y1 := by ring
        _ = (-1) * y1 := by rw [hi]
        _ = -y1 := by ring
  · unfold wAdd phi1728; dsimp only
    have hneg : -x2 - -x1 = -(x2 - x1) := by ring
    have hneg_ne : -x2 - -x1 ≠ 0 := by
      rw [hneg]; intro h0; apply hx; calc x2 - x1 = -(-(x2 - x1)) := by ring
        _ = -0 := by rw [h0]
        _ = 0 := neg_zero
    apply Prod.ext
    · field_simp [hx, hneg_ne]; ring_nf; simp only [hi]; ring
    · have hi3 : i ^ 3 = -i := by calc i ^ 3 = i ^ 2 * i := by ring
        _ = (-1) * i := by rw [hi]
        _ = -i := by ring
      field_simp [hx, hneg_ne]; ring_nf; simp only [hi, hi3]; ring
  · calc t ^ 2 + (-t) ^ 2 + (2 * y) ^ 2 + (-2 * y) ^ 2 = 2 * (t ^ 2 + 4 * y ^ 2) := by ring
      _ = 2 * (4 * p) := by rw [← hcm]
      _ = 8 * p := by ring
  · have hy : 4 * y ^ 2 = 4 * p - t ^ 2 := by
      calc 4 * y ^ 2 = (t ^ 2 + 4 * y ^ 2) - t ^ 2 := by ring
        _ = 4 * p - t ^ 2 := by rw [← hcm]
    calc (p + 1 - t) * (p + 1 + t) * (p + 1 - 2 * y) * (p + 1 + 2 * y)
        = ((p + 1) ^ 2 - t ^ 2) * ((p + 1) ^ 2 - 4 * y ^ 2) := by ring
      _ = ((p + 1) ^ 2 - t ^ 2) * ((p + 1) ^ 2 - (4 * p - t ^ 2)) := by rw [hy]
      _ = p ^ 4 + 1 - ((t ^ 2 - 2 * p) ^ 2 - 2 * p ^ 2) := by ring

end B29A_1
