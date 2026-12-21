import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B25C_1

def j0Add {F : Type*} [Field F] (P Q : F × F) : F × F :=
  let lam := (Q.2 - P.2) / (Q.1 - P.1)
  let x3 := lam ^ 2 - P.1 - Q.1
  (x3, lam * (P.1 - x3) - P.2)

/-- Eisenträger-Lauter-Montgomery (CT-RSA 2003) `y3`-free affine `2P + Q = (P + Q) + P` formula:
    skips computing `y(P + Q)` by using `lam2 = -lam1 - 2*y1 / (x3 - x1)` directly! -/
def elm2PAddQ {F : Type*} [Field F] (P Q : F × F) : F × F :=
  let lam1 := (Q.2 - P.2) / (Q.1 - P.1)
  let x3 := lam1 ^ 2 - P.1 - Q.1
  let lam2 := -lam1 - 2 * P.2 / (x3 - P.1)
  let x4 := lam2 ^ 2 - P.1 - x3
  (x4, lam2 * (P.1 - x4) - P.2)

/-- Eisenträger-Lauter-Montgomery (2003) `y3`-Free `2P + Q` Exact Equivalence & CM `φ`-Equivariance
    Theorem over ANY `Field F`. -/
theorem elm_2p_plus_q_exact_and_cm {F : Type*} [Field F] (β x1 y1 x2 y2 : F)
    (hβ : β ^ 3 = 1) (hd1 : x2 - x1 ≠ 0)
    (hd2 : ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2 - x1 ≠ 0) :
    (elm2PAddQ (x1, y1) (x2, y2) = j0Add (j0Add (x1, y1) (x2, y2)) (x1, y1)) ∧
    (elm2PAddQ (β * x1, y1) (β * x2, y2) =
      (β * (elm2PAddQ (x1, y1) (x2, y2)).1, (elm2PAddQ (x1, y1) (x2, y2)).2)) := by
  have hβne : β ≠ 0 := fun h0 => by rw [h0] at hβ; norm_num at hβ
  have hlam2 : ∀ (l : F) (x3 : F), x3 - x1 ≠ 0 →
      (y1 - (l * (x1 - x3) - y1)) / (x1 - x3) = -l - 2 * y1 / (x3 - x1) := by
    intro l x3 hne
    have hneg : x1 - x3 ≠ 0 := by
      intro h0; apply hne; calc x3 - x1 = -(x1 - x3) := by ring
        _ = -0 := by rw [h0]
        _ = 0 := neg_zero
    field_simp; ring
  constructor
  · unfold elm2PAddQ j0Add; dsimp only
    set l1 := (y2 - y1) / (x2 - x1)
    set x3 := l1 ^ 2 - x1 - x2
    have hl : (y1 - (l1 * (x1 - x3) - y1)) / (x1 - x3) = -l1 - 2 * y1 / (x3 - x1) :=
      hlam2 l1 x3 hd2
    rw [hl]
    apply Prod.ext
    · ring
    · set l2 := -l1 - 2 * y1 / (x3 - x1)
      have hsub : x3 - (l2 ^ 2 - x3 - x1) = x1 - (l2 ^ 2 - x1 - x3) + (x3 - x1) := by ring
      calc l2 * (x1 - (l2 ^ 2 - x1 - x3)) - y1
          = l2 * (x3 - (l2 ^ 2 - x3 - x1)) - (l2 * (x3 - x1) + y1) := by ring
        _ = l2 * (x3 - (l2 ^ 2 - x3 - x1)) - (l1 * (x1 - x3) - y1) := by
              congr 1
              dsimp only [l2]
              field_simp [hd2]; ring
  · unfold elm2PAddQ; dsimp only
    have hlam1_cm : (y2 - y1) / (β * x2 - β * x1) = β ^ 2 * ((y2 - y1) / (x2 - x1)) := by
      have hden : β * x2 - β * x1 = β * (x2 - x1) := by ring
      rw [hden]; field_simp; rw [hβ]; ring
    have hx3_cm : ((y2 - y1) / (β * x2 - β * x1)) ^ 2 - β * x1 - β * x2 =
        β * (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2) := by
      rw [hlam1_cm]
      set l1 := (y2 - y1) / (x2 - x1)
      calc (β ^ 2 * l1) ^ 2 - β * x1 - β * x2 = β ^ 3 * (β * l1 ^ 2) - β * x1 - β * x2 := by ring
        _ = 1 * (β * l1 ^ 2) - β * x1 - β * x2 := by rw [hβ]
        _ = β * (l1 ^ 2 - x1 - x2) := by ring
    have hlam2_cm :
        -((y2 - y1) / (β * x2 - β * x1)) -
          2 * y1 / (((y2 - y1) / (β * x2 - β * x1)) ^ 2 - β * x1 - β * x2 - β * x1) =
        β ^ 2 * (-((y2 - y1) / (x2 - x1)) -
          2 * y1 / (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2 - x1)) := by
      rw [hx3_cm, hlam1_cm]
      set l1 := (y2 - y1) / (x2 - x1)
      set x3 := l1 ^ 2 - x1 - x2
      have hsub : β * x3 - β * x1 = β * (x3 - x1) := by ring
      rw [hsub]; field_simp [hd2]; rw [hβ]; ring
    rw [hlam2_cm, hx3_cm]
    set l2 := -((y2 - y1) / (x2 - x1)) - 2 * y1 / (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2 - x1)
    set x3 := ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2
    apply Prod.ext
    · calc (β ^ 2 * l2) ^ 2 - β * x1 - β * x3 = β ^ 3 * (β * l2 ^ 2) - β * x1 - β * x3 := by ring
        _ = 1 * (β * l2 ^ 2) - β * x1 - β * x3 := by rw [hβ]
        _ = β * (l2 ^ 2 - x1 - x3) := by ring
    · calc β ^ 2 * l2 * (β * x1 - ((β ^ 2 * l2) ^ 2 - β * x1 - β * x3)) - y1
          = β ^ 3 * (l2 * (x1 + x1 + x3)) - (β ^ 3) ^ 2 * l2 ^ 3 - y1 := by ring
        _ = 1 * (l2 * (x1 + x1 + x3)) - 1 ^ 2 * l2 ^ 3 - y1 := by rw [hβ]
        _ = l2 * (x1 - (l2 ^ 2 - x1 - x3)) - y1 := by ring

end B25C_1
