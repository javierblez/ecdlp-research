import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B42D_2

def f3 {R : Type*} [CommRing R] (b x : R) : R := 3 * x * (x ^ 3 + 4 * b)
def f4 {R : Type*} [CommRing R] (b x : R) : R := 2 * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2)
def Y4 {R : Type*} [CommRing R] (b x : R) : R := 4 * (x ^ 3 + b)
def psi5 {R : Type*} [CommRing R] (b x : R) : R := (Y4 b x) ^ 2 * f4 b x - (f3 b x) ^ 3
def psi7 {R : Type*} [CommRing R] (b x : R) : R :=
  psi5 b x * (f3 b x) ^ 3 - (Y4 b x) ^ 2 * (f4 b x) ^ 3

/-- Exact `j = 0` Characteristic-5 Supersingularity (`ψ_5(x) = -b^4 ≠ 0`) vs Characteristic-7
    Ordinary (`ψ_7(x) = 0` at `x^3 = 4*b`) `p`-Torsion Dichotomy over ANY `CommRing R` / `Field F`. -/
theorem j0_char5_supersingular_vs_char7_ordinary_ring {R : Type*} [CommRing R] (b x : R) :
    let t := x ^ 3
    (psi5 b x = 5 * (t ^ 4 + 76 * b * t ^ 3 - 48 * b ^ 2 * t ^ 2 - 320 * b ^ 3 * t - 51 * b ^ 4) - b ^ 4) ∧
    ((5 : R) = 0 → psi5 b x = -b ^ 4) ∧
    ((7 : R) = 0 → psi7 b x = 3 * b * (t - 4 * b) ^ 7 ∧ (x ^ 3 = 4 * b → psi7 b x = 0)) := by
  dsimp only
  have h5 : psi5 b x =
      5 * ((x ^ 3) ^ 4 + 76 * b * (x ^ 3) ^ 3 - 48 * b ^ 2 * (x ^ 3) ^ 2 -
           320 * b ^ 3 * (x ^ 3) - 51 * b ^ 4) - b ^ 4 := by
    unfold psi5 Y4 f4 f3; ring
  have h7fac : psi7 b x =
      (3 * b * (x ^ 3 - 4 * b) + 7 * ((x ^ 3) ^ 2 - b * (x ^ 3) + 4 * b ^ 2)) *
      (((x ^ 3) ^ 6 + 4 * b * (x ^ 3) ^ 5 + 2 * b ^ 2 * (x ^ 3) ^ 4 + b ^ 3 * (x ^ 3) ^ 3 +
        4 * b ^ 4 * (x ^ 3) ^ 2 + 2 * b ^ 5 * (x ^ 3) + b ^ 6) +
       7 * (80 * b * (x ^ 3) ^ 5 - 830 * b ^ 2 * (x ^ 3) ^ 4 - 17591 * b ^ 3 * (x ^ 3) ^ 3 -
            27100 * b ^ 4 * (x ^ 3) ^ 2 - 7022 * b ^ 5 * (x ^ 3) + 585 * b ^ 6)) := by
    unfold psi7 psi5 Y4 f4 f3; ring
  have h7pow : (x ^ 3 - 4 * b) *
      ((x ^ 3) ^ 6 + 4 * b * (x ^ 3) ^ 5 + 2 * b ^ 2 * (x ^ 3) ^ 4 + b ^ 3 * (x ^ 3) ^ 3 +
       4 * b ^ 4 * (x ^ 3) ^ 2 + 2 * b ^ 5 * (x ^ 3) + b ^ 6) =
      (x ^ 3 - 4 * b) ^ 7 +
      7 * (4 * b * (x ^ 3) ^ 6 - 50 * b ^ 2 * (x ^ 3) ^ 5 + 319 * b ^ 3 * (x ^ 3) ^ 4 -
           1280 * b ^ 4 * (x ^ 3) ^ 3 + 3070 * b ^ 5 * (x ^ 3) ^ 2 -
           4097 * b ^ 6 * (x ^ 3) + 2340 * b ^ 7) := by ring
  refine ⟨h5, ?_, ?_⟩
  · intro hc5; rw [h5, hc5]; ring
  · intro hc7
    have h7eq : psi7 b x = 3 * b * (x ^ 3 - 4 * b) ^ 7 := by
      rw [h7fac, hc7]
      have h1 : (3 * b * (x ^ 3 - 4 * b) + 0 * ((x ^ 3) ^ 2 - b * (x ^ 3) + 4 * b ^ 2)) *
          ((x ^ 3) ^ 6 + 4 * b * (x ^ 3) ^ 5 + 2 * b ^ 2 * (x ^ 3) ^ 4 + b ^ 3 * (x ^ 3) ^ 3 +
           4 * b ^ 4 * (x ^ 3) ^ 2 + 2 * b ^ 5 * (x ^ 3) + b ^ 6 +
           0 * (80 * b * (x ^ 3) ^ 5 - 830 * b ^ 2 * (x ^ 3) ^ 4 - 17591 * b ^ 3 * (x ^ 3) ^ 3 -
                27100 * b ^ 4 * (x ^ 3) ^ 2 - 7022 * b ^ 5 * (x ^ 3) + 585 * b ^ 6)) =
          3 * b * ((x ^ 3 - 4 * b) *
            ((x ^ 3) ^ 6 + 4 * b * (x ^ 3) ^ 5 + 2 * b ^ 2 * (x ^ 3) ^ 4 + b ^ 3 * (x ^ 3) ^ 3 +
             4 * b ^ 4 * (x ^ 3) ^ 2 + 2 * b ^ 5 * (x ^ 3) + b ^ 6)) := by ring
      rw [h1, h7pow, hc7]; ring
    refine ⟨h7eq, fun hx => by rw [h7eq, hx]; ring⟩

/-- Field Corollary: Over ANY `Field F` of characteristic 5 with `b ≠ 0`, `ψ_5(x)` has ZERO roots
    in `F` (certifying `E_b[5](F) = {O}` supersingularity!). -/
theorem j0_char5_no_five_torsion_field {F : Type*} [Field F] (b : F)
    (hc5 : (5 : F) = 0) (hb : b ≠ 0) : ∀ x : F, psi5 b x ≠ 0 := by
  intro x
  rw [(j0_char5_supersingular_vs_char7_ordinary_ring b x).2.1 hc5]
  exact neg_ne_zero.mpr (pow_ne_zero 4 hb)

end B42D_2
