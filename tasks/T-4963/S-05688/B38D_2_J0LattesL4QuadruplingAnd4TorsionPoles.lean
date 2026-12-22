import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B38D_2

def lattes2 {F : Type*} [Field F] (b t : F) : F :=
  t * (t - 8 * b) ^ 3 / (64 * (t + b) ^ 3)

/-- `j = 0` degree-16 `G_6`-quotient Lattès quadrupling map `L_4(t) = L_2(L_2(t))` on `ℙ^1`. -/
def lattes4 {F : Type*} [Field F] (b t : F) : F :=
  t * (t - 8 * b) ^ 3 * (t ^ 4 - 536 * b * t ^ 3 - 1344 * b ^ 2 * t ^ 2 - 2048 * b ^ 3 * t - 512 * b ^ 4) ^ 3 /
  (4096 * (t + b) ^ 3 * (t ^ 2 + 20 * b * t - 8 * b ^ 2) ^ 6)

/-- `j = 0` Degree-16 `G_6`-Quotient Lattès Quadrupling `L_4(t) = L_2(L_2(t))`, Exact Perfect-Square
    4-Torsion Pole Factorization (`t^2 + 20*b*t - 8*b^2 = 0`) & Sextic-Twist Equivariance Theorem. -/
theorem j0_lattes_l4_quadrupling_and_4torsion_poles {F : Type*} [Field F]
    (b : F) (h2 : (2 : F) ≠ 0) :
    (∀ t : F, t + b ≠ 0 →
      lattes2 b t + b = (t ^ 2 + 20 * b * t - 8 * b ^ 2) ^ 2 / (64 * (t + b) ^ 3) ∧
      (lattes2 b t + b = 0 ↔ t ^ 2 + 20 * b * t - 8 * b ^ 2 = 0)) ∧
    (∀ t : F, t + b ≠ 0 → t ^ 2 + 20 * b * t - 8 * b ^ 2 ≠ 0 →
      lattes2 b (lattes2 b t) = lattes4 b t) ∧
    (∀ u t : F, u ≠ 0 → t + b ≠ 0 → t ^ 2 + 20 * b * t - 8 * b ^ 2 ≠ 0 →
      lattes4 (u ^ 6 * b) (u ^ 6 * t) = u ^ 6 * lattes4 b t) := by
  have h64 : (64 : F) ≠ 0 := by rw [show (64 : F) = 2 ^ 6 by ring]; exact pow_ne_zero 6 h2
  have h4096 : (4096 : F) ≠ 0 := by rw [show (4096 : F) = 2 ^ 12 by ring]; exact pow_ne_zero 12 h2
  have hadd : ∀ t : F, t + b ≠ 0 →
      lattes2 b t + b = (t ^ 2 + 20 * b * t - 8 * b ^ 2) ^ 2 / (64 * (t + b) ^ 3) := fun t htb => by
    unfold lattes2; field_simp [h64, htb]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro t htb
    refine ⟨hadd t htb, ?_⟩
    rw [hadd t htb]
    have hden : 64 * (t + b) ^ 3 ≠ 0 := mul_ne_zero h64 (pow_ne_zero 3 htb)
    constructor
    · intro h0
      have hsq : (t ^ 2 + 20 * b * t - 8 * b ^ 2) ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right hden
      by_contra hne
      exact pow_ne_zero 2 hne hsq
    · intro h0; rw [h0]; simp
  · intro t htb h4t
    have hsub : lattes2 b t - 8 * b =
        (t ^ 4 - 536 * b * t ^ 3 - 1344 * b ^ 2 * t ^ 2 - 2048 * b ^ 3 * t - 512 * b ^ 4) /
        (64 * (t + b) ^ 3) := by
      unfold lattes2; field_simp [h64, htb]; ring
    change lattes2 b t * (lattes2 b t - 8 * b) ^ 3 / (64 * (lattes2 b t + b) ^ 3) = lattes4 b t
    rw [hsub, hadd t htb]
    unfold lattes2 lattes4
    field_simp [h64, h4096, htb, h4t]; ring
  · intro u t hu htb h4t
    have hu6 : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
    have htb' : u ^ 6 * t + u ^ 6 * b ≠ 0 := by
      rw [← mul_add]; exact mul_ne_zero hu6 htb
    have h4t' : (u ^ 6 * t) ^ 2 + 20 * (u ^ 6 * b) * (u ^ 6 * t) - 8 * (u ^ 6 * b) ^ 2 ≠ 0 := by
      have : (u ^ 6 * t) ^ 2 + 20 * (u ^ 6 * b) * (u ^ 6 * t) - 8 * (u ^ 6 * b) ^ 2 =
          (u ^ 6) ^ 2 * (t ^ 2 + 20 * b * t - 8 * b ^ 2) := by ring
      rw [this]; exact mul_ne_zero (pow_ne_zero 2 hu6) h4t
    unfold lattes4
    field_simp [h4096, htb, h4t, htb', h4t', hu6]

end B38D_2
