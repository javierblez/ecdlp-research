import Mathlib.Tactic

namespace ECDLP.R410J0

def f3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 -
    2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 +
    (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2))

def f3Sym {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  let e1 := x1 + x2 + x3
  let e2 := x1 * x2 + x2 * x3 + x3 * x1
  let e3 := x1 * x2 * x3
  e2 ^ 2 - 4 * e1 * (e3 + b)

def f3Cleared {R : Type*} [CommRing R] (b x1 x2 N3 D3 : R) : R :=
  (x1 - x2) ^ 2 * N3 ^ 2 -
    2 * (x1 * x2 * (x1 + x2) + 2 * b) * N3 * D3 +
    (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2)) * D3 ^ 2

def chordNum {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2

def chordDen {R : Type*} [CommRing R] (x1 x2 : R) : R :=
  (x2 - x1) ^ 2

theorem f3_eq_sym {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    f3 b x1 x2 x3 = f3Sym b x1 x2 x3 := by
  unfold f3 f3Sym
  ring

theorem f3_swap12 {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    f3 b x2 x1 x3 = f3 b x1 x2 x3 := by
  rw [f3_eq_sym, f3_eq_sym]
  unfold f3Sym
  ring

theorem f3_swap23 {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    f3 b x1 x3 x2 = f3 b x1 x2 x3 := by
  rw [f3_eq_sym, f3_eq_sym]
  unfold f3Sym
  ring

theorem f3_collinear_vieta {R : Type*} [CommRing R] (b x1 x2 x3 m c : R)
    (he1 : x1 + x2 + x3 = m ^ 2)
    (he2 : x1 * x2 + x2 * x3 + x3 * x1 = -2 * m * c)
    (he3 : x1 * x2 * x3 = c ^ 2 - b) :
    f3 b x1 x2 x3 = 0 := by
  rw [f3_eq_sym]
  unfold f3Sym
  rw [he1, he2, he3]
  ring

theorem chordNum_on_curve {R : Type*} [CommRing R] (b x1 y1 x2 y2 : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b) :
    chordNum x1 y1 x2 y2 = x1 * x2 * (x1 + x2) + 2 * b - 2 * y1 * y2 := by
  unfold chordNum
  linear_combination h1 + h2

theorem f3_chord_cleared_vanishes {R : Type*} [CommRing R] (b x1 y1 x2 y2 : R)
    (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b) :
    f3Cleared b x1 x2 (chordNum x1 y1 x2 y2) (chordDen x1 x2) = 0 := by
  unfold f3Cleared chordDen
  rw [chordNum_on_curve b x1 y1 x2 y2 h1 h2]
  linear_combination
    4 * (x1 - x2) ^ 2 * y2 ^ 2 * h1 +
    4 * (x1 - x2) ^ 2 * (x1 ^ 3 + b) * h2

theorem f3_chord_field_vanishes {K : Type*} [Field K] (b x1 y1 x2 y2 : K)
    (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b) (hne : x2 - x1 ≠ 0) :
    f3 b x1 x2 (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2) = 0 := by
  have hden : (x2 - x1) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hcl := f3_chord_cleared_vanishes b x1 y1 x2 y2 h1 h2
  unfold f3Cleared chordNum chordDen at hcl
  unfold f3
  have hx3 : ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2 =
      ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) / (x2 - x1) ^ 2 := by
    field_simp [hne]
    ring
  rw [hx3]
  have hmul : (((x1 - x2) ^ 2 *
        (((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) / (x2 - x1) ^ 2) ^ 2 -
      2 * (x1 * x2 * (x1 + x2) + 2 * b) *
        (((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) / (x2 - x1) ^ 2) +
      (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2))) * ((x2 - x1) ^ 2) ^ 2) = 0 := by
    rw [div_pow]
    field_simp [hden]
    linear_combination hcl
  exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hden)

theorem f3_doubling_formula {R : Type*} [CommRing R] (b x x3 : R) :
    f3 b x x x3 = -4 * (x ^ 3 + b) * x3 + x * (x ^ 3 - 8 * b) := by
  unfold f3
  ring

theorem f3_doubling_field_vanishes {K : Type*} [Field K] (b x y : K)
    (hE : y ^ 2 = x ^ 3 + b) (h2y : 2 * y ≠ 0) :
    f3 b x x (((3 * x ^ 2) / (2 * y)) ^ 2 - 2 * x) = 0 := by
  rw [f3_doubling_formula]
  have h4y2 : (2 * y) ^ 2 ≠ 0 := pow_ne_zero 2 h2y
  have hmul : (-4 * (x ^ 3 + b) * (((3 * x ^ 2) / (2 * y)) ^ 2 - 2 * x) +
      x * (x ^ 3 - 8 * b)) * (2 * y) ^ 2 = 0 := by
    have hdiv : (((3 * x ^ 2) / (2 * y)) ^ 2 - 2 * x) * (2 * y) ^ 2 =
        (3 * x ^ 2) ^ 2 - 2 * x * (2 * y) ^ 2 := by
      rw [sub_mul, div_pow, div_mul_cancel₀ _ h4y2]
    calc (-4 * (x ^ 3 + b) * (((3 * x ^ 2) / (2 * y)) ^ 2 - 2 * x) +
            x * (x ^ 3 - 8 * b)) * (2 * y) ^ 2
        = -4 * (x ^ 3 + b) * ((((3 * x ^ 2) / (2 * y)) ^ 2 - 2 * x) * (2 * y) ^ 2) +
            x * (x ^ 3 - 8 * b) * (2 * y) ^ 2 := by ring
      _ = -4 * (x ^ 3 + b) * ((3 * x ^ 2) ^ 2 - 2 * x * (2 * y) ^ 2) +
            x * (x ^ 3 - 8 * b) * (2 * y) ^ 2 := by rw [hdiv]
      _ = 0 := by linear_combination 36 * x ^ 4 * hE
  exact (mul_eq_zero.mp hmul).resolve_right h4y2

theorem H1 {R : Type*} [CommRing R] (b x1 y1 x2 y2 x3 m c : R) :
    ((x1 + x2 + x3 = m ^ 2 ∧
      x1 * x2 + x2 * x3 + x3 * x1 = -2 * m * c ∧
      x1 * x2 * x3 = c ^ 2 - b) → f3 b x1 x2 x3 = 0) ∧
    ((y1 ^ 2 = x1 ^ 3 + b ∧ y2 ^ 2 = x2 ^ 3 + b) →
      f3Cleared b x1 x2 (chordNum x1 y1 x2 y2) (chordDen x1 x2) = 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨he1, he2, he3⟩
    exact f3_collinear_vieta b x1 x2 x3 m c he1 he2 he3
  · rintro ⟨h1, h2⟩
    exact f3_chord_cleared_vanishes b x1 y1 x2 y2 h1 h2

end ECDLP.R410J0
