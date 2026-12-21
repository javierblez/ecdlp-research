import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B10G_1

/-- Shoup GGM degree-1 root bound (ECDLP queries): over any integral domain `R`, a nonzero
    linear polynomial `a*X + b` (`a ≠ 0`) has at most one root. -/
theorem ggm_linear_at_most_one_root {R : Type*} [CommRing R] [IsDomain R]
    (a b x1 x2 : R) (ha : a ≠ 0)
    (h1 : a * x1 + b = 0) (h2 : a * x2 + b = 0) :
    x1 = x2 := by
  have hmul : a * (x1 - x2) = 0 := by
    calc a * (x1 - x2) = (a * x1 + b) - (a * x2 + b) := by ring
      _ = 0 - 0 := by rw [h1, h2]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hmul with h0 | hdiff
  · exact absurd h0 ha
  · exact sub_eq_zero.mp hdiff

/-- Shoup GGM degree-2 root bound (DDH/CDH/bilinear queries): over any integral domain `R`,
    a nonzero quadratic `a*X^2 + b*X + c` (`a ≠ 0`) cannot have three pairwise distinct roots. -/
theorem ggm_quadratic_at_most_two_roots {R : Type*} [CommRing R] [IsDomain R]
    (a b c x1 x2 x3 : R) (ha : a ≠ 0)
    (h1 : a * x1 ^ 2 + b * x1 + c = 0)
    (h2 : a * x2 ^ 2 + b * x2 + c = 0)
    (h3 : a * x3 ^ 2 + b * x3 + c = 0) :
    x1 = x2 ∨ x1 = x3 ∨ x2 = x3 := by
  by_cases h12 : x1 = x2
  · exact Or.inl h12
  · by_cases h13 : x1 = x3
    · exact Or.inr (Or.inl h13)
    · right; right
      have hd12 : (x1 - x2) * (a * (x1 + x2) + b) = 0 := by
        calc (x1 - x2) * (a * (x1 + x2) + b)
            = (a * x1 ^ 2 + b * x1 + c) - (a * x2 ^ 2 + b * x2 + c) := by ring
          _ = 0 - 0 := by rw [h1, h2]
          _ = 0 := by ring
      have hd13 : (x1 - x3) * (a * (x1 + x3) + b) = 0 := by
        calc (x1 - x3) * (a * (x1 + x3) + b)
            = (a * x1 ^ 2 + b * x1 + c) - (a * x3 ^ 2 + b * x3 + c) := by ring
          _ = 0 - 0 := by rw [h1, h3]
          _ = 0 := by ring
      have hs12 : a * (x1 + x2) + b = 0 :=
        (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12)
      have hs13 : a * (x1 + x3) + b = 0 :=
        (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr h13)
      have hmul : a * (x2 - x3) = 0 := by
        calc a * (x2 - x3) = (a * (x1 + x2) + b) - (a * (x1 + x3) + b) := by ring
          _ = 0 - 0 := by rw [hs12, hs13]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha)

end B10G_1
