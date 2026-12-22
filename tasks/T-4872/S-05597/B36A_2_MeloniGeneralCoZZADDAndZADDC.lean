import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B36A_2

/-- Meloni (WAIFI 2007) Co-Z Jacobian addition `ZADD` for general `(a, b)` curves. -/
def coZAdd {F : Type*} [Field F] (X1 Y1 X2 Y2 Z : F) : F × F × F :=
  let A := (X2 - X1) ^ 2
  let B := X1 * A
  let C := X2 * A
  let X3 := (Y2 - Y1) ^ 2 - B - C
  (X3, (Y2 - Y1) * (B - X3) - Y1 * (C - B), Z * (X2 - X1))

/-- Meloni (WAIFI 2007) Co-Z Jacobian conjugate addition `ZADDC` (`P - Q` sharing `Z3`). -/
def coZAddC {F : Type*} [Field F] (X1 Y1 X2 Y2 Z : F) : F × F × F :=
  let A := (X2 - X1) ^ 2
  let B := X1 * A
  let C := X2 * A
  let X3 := (Y2 + Y1) ^ 2 - B - C
  (X3, -(Y2 + Y1) * (B - X3) - Y1 * (C - B), Z * (X2 - X1))

def affAdd {F : Type*} [Field F] (P Q : F × F) : F × F :=
  let lam := (Q.2 - P.2) / (Q.1 - P.1)
  let x3 := lam ^ 2 - P.1 - Q.1
  (x3, lam * (P.1 - x3) - P.2)

/-- Meloni (WAIFI 2007) General `(a, b)` Co-Z Jacobian `ZADD` & Conjugate `ZADDC` Affine Equivalence
    & Curve Closure Theorem over ANY `Field F`. -/
theorem meloni_general_coz_zadd_and_zaddc {F : Type*} [Field F]
    (a b X1 Y1 X2 Y2 Z : F) :
    let (X3, Y3, Z3) := coZAdd X1 Y1 X2 Y2 Z
    let (X3c, Y3c, Z3c) := coZAddC X1 Y1 X2 Y2 Z
    (Z3 = Z3c) ∧
    (Z ≠ 0 → X1 ≠ X2 →
      Z3 ≠ 0 ∧
      (X3 / Z3 ^ 2, Y3 / Z3 ^ 3) = affAdd (X1 / Z ^ 2, Y1 / Z ^ 3) (X2 / Z ^ 2, Y2 / Z ^ 3) ∧
      (X3c / Z3c ^ 2, Y3c / Z3c ^ 3) = affAdd (X1 / Z ^ 2, Y1 / Z ^ 3) (X2 / Z ^ 2, -(Y2 / Z ^ 3))) ∧
    (Y1 ^ 2 = X1 ^ 3 + a * X1 * Z ^ 4 + b * Z ^ 6 →
      Y2 ^ 2 = X2 ^ 3 + a * X2 * Z ^ 4 + b * Z ^ 6 →
      Y3 ^ 2 = X3 ^ 3 + a * X3 * Z3 ^ 4 + b * Z3 ^ 6 ∧
      Y3c ^ 2 = X3c ^ 3 + a * X3c * Z3c ^ 4 + b * Z3c ^ 6) := by
  dsimp only
  refine ⟨rfl, ?_, ?_⟩
  · intro hZ hne
    unfold coZAdd coZAddC affAdd; dsimp only
    set d := X2 - X1
    have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hZ3 : Z * d ≠ 0 := mul_ne_zero hZ hd
    have hdx : X2 / Z ^ 2 - X1 / Z ^ 2 ≠ 0 := by
      intro h0; apply hd
      have h1 : X2 / Z ^ 2 = X1 / Z ^ 2 := sub_eq_zero.mp h0
      have h2 := congrArg (fun t => t * Z ^ 2) h1
      have hZ2 : Z ^ 2 ≠ 0 := pow_ne_zero 2 hZ
      rw [div_mul_cancel₀ _ hZ2, div_mul_cancel₀ _ hZ2] at h2
      exact sub_eq_zero.mpr h2
    have hlam1 : (Y2 / Z ^ 3 - Y1 / Z ^ 3) / (X2 / Z ^ 2 - X1 / Z ^ 2) = (Y2 - Y1) / (Z * d) := by
      have hZ2 : Z ^ 2 ≠ 0 := pow_ne_zero 2 hZ
      have hZ3p : Z ^ 3 ≠ 0 := pow_ne_zero 3 hZ
      rw [div_eq_div_iff hdx hZ3]
      have hx : (X2 / Z ^ 2 - X1 / Z ^ 2) * Z ^ 2 = d := by dsimp only [d]; field_simp [hZ2]
      have hy : (Y2 / Z ^ 3 - Y1 / Z ^ 3) * Z ^ 3 = Y2 - Y1 := by field_simp [hZ3p]
      apply mul_right_cancel₀ hZ3p
      calc (Y2 / Z ^ 3 - Y1 / Z ^ 3) * (Z * d) * Z ^ 3
          = ((Y2 / Z ^ 3 - Y1 / Z ^ 3) * Z ^ 3) * (Z * d) := by ring
        _ = (Y2 - Y1) * (Z * d) := by rw [hy]
        _ = (Y2 - Y1) * (Z * ((X2 / Z ^ 2 - X1 / Z ^ 2) * Z ^ 2)) := by rw [hx]
        _ = (Y2 - Y1) * (X2 / Z ^ 2 - X1 / Z ^ 2) * Z ^ 3 := by ring
    have hlam2 : (-(Y2 / Z ^ 3) - Y1 / Z ^ 3) / (X2 / Z ^ 2 - X1 / Z ^ 2) = -(Y2 + Y1) / (Z * d) := by
      have hZ2 : Z ^ 2 ≠ 0 := pow_ne_zero 2 hZ
      have hZ3p : Z ^ 3 ≠ 0 := pow_ne_zero 3 hZ
      rw [div_eq_div_iff hdx hZ3]
      have hx : (X2 / Z ^ 2 - X1 / Z ^ 2) * Z ^ 2 = d := by dsimp only [d]; field_simp [hZ2]
      have hy : (-(Y2 / Z ^ 3) - Y1 / Z ^ 3) * Z ^ 3 = -(Y2 + Y1) := by field_simp [hZ3p]; ring
      apply mul_right_cancel₀ hZ3p
      calc (-(Y2 / Z ^ 3) - Y1 / Z ^ 3) * (Z * d) * Z ^ 3
          = ((-(Y2 / Z ^ 3) - Y1 / Z ^ 3) * Z ^ 3) * (Z * d) := by ring
        _ = -(Y2 + Y1) * (Z * d) := by rw [hy]
        _ = -(Y2 + Y1) * (Z * ((X2 / Z ^ 2 - X1 / Z ^ 2) * Z ^ 2)) := by rw [hx]
        _ = -(Y2 + Y1) * (X2 / Z ^ 2 - X1 / Z ^ 2) * Z ^ 3 := by ring
    refine ⟨hZ3, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · rw [hlam1]; field_simp [hZ, hd]
    · rw [hlam1]; field_simp [hZ, hd]; dsimp only [d]; ring
    · rw [hlam2]; field_simp [hZ, hd]
    · rw [hlam2]; field_simp [hZ, hd]; dsimp only [d]; ring
  · intro hon1 hon2
    have hclose : ∀ y2 : F, y2 ^ 2 = X2 ^ 3 + a * X2 * Z ^ 4 + b * Z ^ 6 →
        let (X3, Y3, Z3) := coZAdd X1 Y1 X2 y2 Z
        Y3 ^ 2 = X3 ^ 3 + a * X3 * Z3 ^ 4 + b * Z3 ^ 6 := by
      intro y2 hy2
      unfold coZAdd; dsimp only
      set d := X2 - X1
      have hbz : b * Z ^ 6 = Y1 ^ 2 - X1 ^ 3 - a * X1 * Z ^ 4 := by rw [hon1]; ring
      have haz : a * d * Z ^ 4 = (y2 ^ 2 - Y1 ^ 2) - (X2 ^ 3 - X1 ^ 3) := by
        calc a * d * Z ^ 4 = (X2 ^ 3 + a * X2 * Z ^ 4 + b * Z ^ 6) -
              (X1 ^ 3 + a * X1 * Z ^ 4 + b * Z ^ 6) - (X2 ^ 3 - X1 ^ 3) := by dsimp only [d]; ring
          _ = (y2 ^ 2 - Y1 ^ 2) - (X2 ^ 3 - X1 ^ 3) := by rw [← hy2, ← hon1]
      set X3 := (y2 - Y1) ^ 2 - X1 * d ^ 2 - X2 * d ^ 2
      rw [← sub_eq_zero]
      calc ((y2 - Y1) * (X1 * d ^ 2 - X3) - Y1 * (X2 * d ^ 2 - X1 * d ^ 2)) ^ 2 -
           (X3 ^ 3 + a * X3 * (Z * d) ^ 4 + b * (Z * d) ^ 6)
          = ((y2 - Y1) * (X1 * d ^ 2 - X3) - Y1 * (X2 * d ^ 2 - X1 * d ^ 2)) ^ 2 - X3 ^ 3 -
            a * X3 * Z ^ 4 * d ^ 4 - (b * Z ^ 6) * d ^ 6 := by ring
        _ = ((y2 - Y1) * (X1 * d ^ 2 - X3) - Y1 * (X2 * d ^ 2 - X1 * d ^ 2)) ^ 2 - X3 ^ 3 -
            (Y1 ^ 2 - X1 ^ 3) * d ^ 6 - (a * d * Z ^ 4) * d ^ 3 * (X3 - X1 * d ^ 2) := by
              rw [hbz]; ring
        _ = ((y2 - Y1) * (X1 * d ^ 2 - X3) - Y1 * (X2 * d ^ 2 - X1 * d ^ 2)) ^ 2 - X3 ^ 3 -
            (Y1 ^ 2 - X1 ^ 3) * d ^ 6 - ((y2 ^ 2 - Y1 ^ 2) - (X2 ^ 3 - X1 ^ 3)) * d ^ 3 * (X3 - X1 * d ^ 2) := by
              rw [haz]
        _ = 0 := by dsimp only [X3, d]; ring
    refine ⟨hclose Y2 hon2, ?_⟩
    have hneg : (-Y2) ^ 2 = X2 ^ 3 + a * X2 * Z ^ 4 + b * Z ^ 6 := by rw [neg_sq]; exact hon2
    have hc := hclose (-Y2) hneg
    have heq : coZAddC X1 Y1 X2 Y2 Z = coZAdd X1 Y1 X2 (-Y2) Z := by
      unfold coZAddC coZAdd; dsimp only
      apply Prod.ext <;> [ring; (apply Prod.ext <;> ring)]
    rw [heq]; exact hc

end B36A_2
