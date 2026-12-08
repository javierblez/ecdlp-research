import Mathlib

namespace ChordIdentity

section Polynomial

variable {R : Type*} [CommRing R]

def s3 (a b x y z : R) : R :=
  (x - y)^2 * z^2 - 2 * ((x + y) * (x * y + a) + 2 * b) * z
    + (x * y - a)^2 - 4 * b * (x + y)

def s3Pair (a b e₁ e₂ z : R) : R :=
  (e₁^2 - 4 * e₂) * z^2 - 2 * (e₁ * (e₂ + a) + 2 * b) * z
    + (e₂ - a)^2 - 4 * b * e₁

theorem s3_pair_rewrite (a b x y z : R) :
    s3 a b x y z = s3Pair a b (x + y) (x * y) z := by
  unfold s3 s3Pair
  ring

theorem s3_elementary (a b x y z : R) :
    s3 a b x y z =
      (x * y + x * z + y * z - a)^2 - 4 * (x + y + z) * (x * y * z + b) := by
  unfold s3
  ring

theorem s3_symmetric (a b x y z : R) :
    s3 a b x y z = s3 a b x z y ∧
    s3 a b x y z = s3 a b y x z ∧
    s3 a b x y z = s3 a b y z x ∧
    s3 a b x y z = s3 a b z x y ∧
    s3 a b x y z = s3 a b z y x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold s3 <;> ring

end Polynomial

section Chord

variable {K : Type*} [Field K]

theorem s3_chord (a b x₁ y₁ x₂ y₂ : K)
    (h₁ : y₁^2 = x₁^3 + a * x₁ + b)
    (h₂ : y₂^2 = x₂^3 + a * x₂ + b)
    (hne : x₁ ≠ x₂) :
    s3 a b x₁ x₂ (((y₂ - y₁) / (x₂ - x₁))^2 - x₁ - x₂) = 0 := by
  let m := (y₂ - y₁) / (x₂ - x₁)
  let c := y₁ - m * x₁
  let z := m^2 - x₁ - x₂
  change s3 a b x₁ x₂ z = 0
  have hslope : m * (x₂ - x₁) = y₂ - y₁ := by
    dsimp [m]
    field_simp [sub_ne_zero.mpr hne.symm]
  have hline₁ : m * x₁ + c = y₁ := by
    dsimp only [c]
    ring
  have hline₂ : m * x₂ + c = y₂ := by
    dsimp only [c]
    linear_combination hslope
  have hfirst : (m * x₁ + c)^2 = x₁^3 + a * x₁ + b := by
    rw [hline₁]
    exact h₁
  have hsecond : (m * x₂ + c)^2 = x₂^3 + a * x₂ + b := by
    rw [hline₂]
    exact h₂
  -- The difference of the two curve equations has the factor x₁ - x₂.
  have hproduct : (x₁ - x₂) *
      (x₁^2 + x₁ * x₂ + x₂^2 - m^2 * (x₁ + x₂) + a - 2 * m * c) = 0 := by
    linear_combination hsecond - hfirst
  have hquad := (mul_eq_zero.mp hproduct).resolve_left (sub_ne_zero.mpr hne)
  have hsum : x₁ + x₂ + z = m^2 := by
    dsimp only [z]
    ring
  have hpair : x₁ * x₂ + x₁ * z + x₂ * z = a - 2 * m * c := by
    dsimp only [z]
    linear_combination -hquad
  have htriple : x₁ * x₂ * z = c^2 - b := by
    dsimp only [z]
    linear_combination (-x₁) * hquad - hfirst
  rw [s3_elementary, hpair, hsum, htriple]
  ring

end Chord

end ChordIdentity
