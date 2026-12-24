import Mathlib.Tactic

namespace ECDLP.R355

/--
Main theorem `ECDLP.R355.H1`: RFC 9380 Simplified SWU master identity over any `CommRing R`.
Whenever `a * (t ^ 2 + t) * x1 = -b * (t ^ 2 + t + 1)`, the short Weierstrass cubic
`g(x) = x ^ 3 + a * x + b` satisfies `g(t * x1) = t ^ 3 * g(x1)` identically.
-/
theorem H1 {R : Type*} [CommRing R] (a b t x1 : R)
    (h : a * (t ^ 2 + t) * x1 = -b * (t ^ 2 + t + 1)) :
    (t * x1) ^ 3 + a * (t * x1) + b = t ^ 3 * (x1 ^ 3 + a * x1 + b) := by
  linear_combination -(t - 1) * h

/--
Explicit RFC 9380 §6.6.2 field instantiation:
over any field `F` with `a ≠ 0` and `t ^ 2 + t ≠ 0`, setting
`x1 = -(b / a) * (1 + 1 / (t ^ 2 + t))` and `x2 = t * x1` satisfies the linear relation
`a * (t ^ 2 + t) * x1 = -b * (t ^ 2 + t + 1)` and hence `g(x2) = t ^ 3 * g(x1)`.
-/
theorem swu_explicit_field_formula {F : Type*} [Field F] (a b t : F)
    (ha : a ≠ 0) (ht : t ^ 2 + t ≠ 0) :
    let x1 : F := -(b / a) * (1 + 1 / (t ^ 2 + t))
    let x2 : F := t * x1
    a * (t ^ 2 + t) * x1 = -b * (t ^ 2 + t + 1) ∧
    x2 ^ 3 + a * x2 + b = t ^ 3 * (x1 ^ 3 + a * x1 + b) := by
  intro x1 x2
  have hlin : a * (t ^ 2 + t) * x1 = -b * (t ^ 2 + t + 1) := by
    dsimp only [x1]
    set D : F := t ^ 2 + t
    field_simp [ha, ht]
  exact ⟨hlin, H1 a b t x1 hlin⟩

/--
Non-square twist ratio and curve-membership certificates for both SWU branches:
setting `t = Z * u ^ 2`, we have `t ^ 3 = Z * (Z * u ^ 3) ^ 2` and therefore
`g(x2) = Z * (Z * u ^ 3) ^ 2 * g(x1)`.
Consequently:
1. If `g(x1) = y1 ^ 2`, then `(x1, y1)` lies on `E_{a, b}`.
2. If `Z * g(x1) = s ^ 2`, then `(x2, Z * u ^ 3 * s)` lies on `E_{a, b}`.
-/
theorem swu_twist_ratio_and_branch_membership {R : Type*} [CommRing R] (a b Z u x1 : R)
    (h : a * ((Z * u ^ 2) ^ 2 + (Z * u ^ 2)) * x1 =
         -b * ((Z * u ^ 2) ^ 2 + (Z * u ^ 2) + 1)) :
    let t := Z * u ^ 2
    let x2 := t * x1
    let g1 := x1 ^ 3 + a * x1 + b
    let g2 := x2 ^ 3 + a * x2 + b
    t ^ 3 = Z * (Z * u ^ 3) ^ 2 ∧
    g2 = Z * (Z * u ^ 3) ^ 2 * g1 ∧
    (∀ y1 : R, y1 ^ 2 = g1 → y1 ^ 2 = x1 ^ 3 + a * x1 + b) ∧
    (∀ s : R, s ^ 2 = Z * g1 → (Z * u ^ 3 * s) ^ 2 = x2 ^ 3 + a * x2 + b) := by
  intro t x2 g1 g2
  have ht3 : t ^ 3 = Z * (Z * u ^ 3) ^ 2 := by
    dsimp only [t]
    ring
  have hg2 : g2 = Z * (Z * u ^ 3) ^ 2 * g1 := by
    have hm := H1 a b t x1 h
    calc
      g2 = t ^ 3 * g1 := hm
      _ = Z * (Z * u ^ 3) ^ 2 * g1 := by rw [ht3]
  refine ⟨ht3, hg2, ?_, ?_⟩
  · intro y1 hy1
    exact hy1
  · intro s hs
    calc
      (Z * u ^ 3 * s) ^ 2 = (Z * u ^ 3) ^ 2 * s ^ 2 := by ring
      _ = (Z * u ^ 3) ^ 2 * (Z * g1) := by rw [hs]
      _ = Z * (Z * u ^ 3) ^ 2 * g1 := by ring
      _ = x2 ^ 3 + a * x2 + b := hg2.symm

/--
Strict mutual exclusivity of the two SWU branches over any field `F`:
if `Z` is a non-square (`∀ s : F, s ^ 2 ≠ Z`), `u ≠ 0`, and `g(x1) ≠ 0`, then `g(x1)`
and `g(x2)` cannot both be squares in `F`. (Over a finite field `F_p`, this implies
opposite Legendre symbols `χ(g(x2)) = -χ(g(x1))`, so exactly one branch is a square.)
-/
theorem swu_branches_mutually_exclusive {F : Type*} [Field F] (a b Z u x1 : F)
    (hZ : ∀ s : F, s ^ 2 ≠ Z)
    (hu : u ≠ 0)
    (h : a * ((Z * u ^ 2) ^ 2 + (Z * u ^ 2)) * x1 =
         -b * ((Z * u ^ 2) ^ 2 + (Z * u ^ 2) + 1))
    (hg1_ne : x1 ^ 3 + a * x1 + b ≠ 0) :
    ¬ (IsSquare (x1 ^ 3 + a * x1 + b) ∧
       IsSquare ((Z * u ^ 2 * x1) ^ 3 + a * (Z * u ^ 2 * x1) + b)) := by
  rintro ⟨⟨s1, hs1⟩, ⟨s2, hs2⟩⟩
  have hZ_ne : Z ≠ 0 := by
    intro h0
    exact hZ 0 (by rw [h0]; ring)
  have hs1_ne : s1 ≠ 0 := by
    intro h0
    apply hg1_ne
    rw [hs1, h0, mul_zero]
  have hden_ne : Z * u ^ 3 * s1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hZ_ne (pow_ne_zero 3 hu)) hs1_ne
  have hg2 := (swu_twist_ratio_and_branch_membership a b Z u x1 h).2.1
  have hsq : (s2 / (Z * u ^ 3 * s1)) ^ 2 = Z := by
    have hmul : s2 ^ 2 = Z * (Z * u ^ 3 * s1) ^ 2 := by
      calc
        s2 ^ 2 = s2 * s2 := sq s2
        _ = (Z * u ^ 2 * x1) ^ 3 + a * (Z * u ^ 2 * x1) + b := hs2.symm
        _ = Z * (Z * u ^ 3) ^ 2 * (x1 ^ 3 + a * x1 + b) := hg2
        _ = Z * (Z * u ^ 3) ^ 2 * (s1 * s1) := by rw [hs1]
        _ = Z * (Z * u ^ 3 * s1) ^ 2 := by ring
    field_simp [hden_ne]
    linear_combination hmul
  exact hZ (s2 / (Z * u ^ 3 * s1)) hsq

end ECDLP.R355
