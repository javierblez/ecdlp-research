import Mathlib.Tactic

namespace ECDLP.R380

def chordX3 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2

def chordY3 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  -((y1 * (x2 - x1) ^ 3) + (y2 - y1) * (chordX3 x1 y1 x2 y2 - x1 * (x2 - x1) ^ 2))

theorem chord_cubic_syzygy {R : Type*} [CommRing R] (a b x1 y1 x2 y2 t : R) :
    let dx := x2 - x1
    let dy := y2 - y1
    let X3 := chordX3 x1 y1 x2 y2
    (dx ^ 2 * (t ^ 3 + a * t + b) - (y1 * dx + dy * (t - x1)) ^ 2) -
        (t - x1) * (t - x2) * (dx ^ 2 * t - X3) =
      dx * (t - x2) * (y1 ^ 2 - (x1 ^ 3 + a * x1 + b)) -
        dx * (t - x1) * (y2 ^ 2 - (x2 ^ 3 + a * x2 + b)) := by
  unfold chordX3
  ring

theorem chord_cubic_factorization {R : Type*} [CommRing R] (a b x1 y1 x2 y2 t : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    let dx := x2 - x1
    let dy := y2 - y1
    let X3 := chordX3 x1 y1 x2 y2
    dx ^ 2 * (t ^ 3 + a * t + b) - (y1 * dx + dy * (t - x1)) ^ 2 =
      (t - x1) * (t - x2) * (dx ^ 2 * t - X3) := by
  unfold chordX3
  linear_combination (x2 - x1) * (t - x2) * h1 - (x2 - x1) * (t - x1) * h2

theorem chord_swap_invariance {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) :
    chordX3 x2 y2 x1 y1 = chordX3 x1 y1 x2 y2 := by
  unfold chordX3
  ring

theorem chord_third_point_cleared {R : Type*} [CommRing R] (a b x1 y1 x2 y2 : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    let dx := x2 - x1
    let X3 := chordX3 x1 y1 x2 y2
    let Y3 := chordY3 x1 y1 x2 y2
    Y3 ^ 2 = X3 ^ 3 + a * X3 * dx ^ 4 + b * dx ^ 6 := by
  unfold chordY3 chordX3
  linear_combination
    -(x2 - x1) ^ 3 * ((y2 - y1) ^ 2 - (x1 + 2 * x2) * (x2 - x1) ^ 2) * h1 +
    (x2 - x1) ^ 3 * ((y2 - y1) ^ 2 - (2 * x1 + x2) * (x2 - x1) ^ 2) * h2

theorem chord_cubic_field_factorization {K : Type*} [Field K] (a b x1 y1 x2 y2 t : K)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hne : x2 - x1 ≠ 0) :
    let m := (y2 - y1) / (x2 - x1)
    let x3 := m ^ 2 - x1 - x2
    (t ^ 3 + a * t + b) - (y1 + m * (t - x1)) ^ 2 =
      (t - x1) * (t - x2) * (t - x3) := by
  have hdx2 : (x2 - x1) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hfac := chord_cubic_factorization a b x1 y1 x2 y2 t h1 h2
  dsimp only [chordX3] at hfac
  apply mul_right_cancel₀ hdx2
  have hL : ((t ^ 3 + a * t + b) - (y1 + (y2 - y1) / (x2 - x1) * (t - x1)) ^ 2) *
      (x2 - x1) ^ 2 =
      (x2 - x1) ^ 2 * (t ^ 3 + a * t + b) -
        (y1 * (x2 - x1) + (y2 - y1) * (t - x1)) ^ 2 := by
    have hlin : (y1 + (y2 - y1) / (x2 - x1) * (t - x1)) * (x2 - x1) =
        y1 * (x2 - x1) + (y2 - y1) * (t - x1) := by
      rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hne]
    calc ((t ^ 3 + a * t + b) - (y1 + (y2 - y1) / (x2 - x1) * (t - x1)) ^ 2) * (x2 - x1) ^ 2
        = (x2 - x1) ^ 2 * (t ^ 3 + a * t + b) -
            ((y1 + (y2 - y1) / (x2 - x1) * (t - x1)) * (x2 - x1)) ^ 2 := by ring
      _ = (x2 - x1) ^ 2 * (t ^ 3 + a * t + b) -
            (y1 * (x2 - x1) + (y2 - y1) * (t - x1)) ^ 2 := by rw [hlin]
  have hR : (t - x1) * (t - x2) * (t - (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2)) *
      (x2 - x1) ^ 2 =
      (t - x1) * (t - x2) * ((x2 - x1) ^ 2 * t - ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2)) := by
    have hsub : (t - (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2)) * (x2 - x1) ^ 2 =
        (x2 - x1) ^ 2 * t - ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) := by
      rw [sub_mul, sub_mul, sub_mul, div_pow, div_mul_cancel₀ _ hdx2]
      ring
    calc (t - x1) * (t - x2) * (t - (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2)) * (x2 - x1) ^ 2
        = (t - x1) * (t - x2) * ((t - (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2)) * (x2 - x1) ^ 2) := by ring
      _ = (t - x1) * (t - x2) * ((x2 - x1) ^ 2 * t - ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2)) := by rw [hsub]
  rw [hL, hR]
  exact hfac

theorem chord_sum_on_curve_field {K : Type*} [Field K] (a b x1 y1 x2 y2 : K)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hne : x2 - x1 ≠ 0) :
    let m := (y2 - y1) / (x2 - x1)
    let x3 := m ^ 2 - x1 - x2
    let y3 := m * (x1 - x3) - y1
    y3 ^ 2 = x3 ^ 3 + a * x3 + b := by
  have h := chord_cubic_field_factorization a b x1 y1 x2 y2
    (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2) h1 h2 hne
  dsimp only at h ⊢
  linear_combination -h

theorem H1 {R : Type*} [CommRing R] (a b x1 y1 x2 y2 t : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b) :
    let dx := x2 - x1
    let dy := y2 - y1
    let X3 := dy ^ 2 - (x1 + x2) * dx ^ 2
    dx ^ 2 * (t ^ 3 + a * t + b) - (y1 * dx + dy * (t - x1)) ^ 2 =
      (t - x1) * (t - x2) * (dx ^ 2 * t - X3) :=
  chord_cubic_factorization a b x1 y1 x2 y2 t h1 h2

end ECDLP.R380
