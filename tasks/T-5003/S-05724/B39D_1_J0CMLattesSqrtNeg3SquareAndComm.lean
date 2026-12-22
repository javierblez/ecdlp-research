import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B39D_1

def lattesSqrtNeg3 {F : Type*} [Field F] (b t : F) : F :=
  -(t + 4 * b) ^ 3 / (27 * t ^ 2)

def lattes2 {F : Type*} [Field F] (b t : F) : F :=
  t * (t - 8 * b) ^ 3 / (64 * (t + b) ^ 3)

def lattes3 {F : Type*} [Field F] (b t : F) : F :=
  (t ^ 3 - 96 * b * t ^ 2 + 48 * b ^ 2 * t + 64 * b ^ 3) ^ 3 / (729 * t ^ 2 * (t + 4 * b) ^ 6)

/-- `j = 0` Degree-3 CM Lattès Map `L_{√-3}(t) = -(t + 4*b)^3 / (27*t^2)`: Exact CM Descent,
    Iterative Square Factorization `L_{√-3}(L_{√-3}(t)) = L_3(t)` & Commutation with `L_2(t)`. -/
theorem j0_cm_lattes_sqrt_neg3_square_and_comm {F : Type*} [Field F]
    (b : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (∀ x : F, x ≠ 0 → (-(x ^ 3 + 4 * b) / (3 * x ^ 2)) ^ 3 = lattesSqrtNeg3 b (x ^ 3)) ∧
    (∀ t : F, t ≠ 0 → t + 4 * b ≠ 0 →
      lattesSqrtNeg3 b (lattesSqrtNeg3 b t) = lattes3 b t) ∧
    (∀ t : F, t ≠ 0 → t + b ≠ 0 → t - 8 * b ≠ 0 →
      lattes2 b (lattesSqrtNeg3 b t) = lattesSqrtNeg3 b (lattes2 b t)) := by
  have h27 : (27 : F) ≠ 0 := by rw [show (27 : F) = 3 ^ 3 by ring]; exact pow_ne_zero 3 h3
  have h64 : (64 : F) ≠ 0 := by rw [show (64 : F) = 2 ^ 6 by ring]; exact pow_ne_zero 6 h2
  have h729 : (729 : F) ≠ 0 := by rw [show (729 : F) = 3 ^ 6 by ring]; exact pow_ne_zero 6 h3
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold lattesSqrtNeg3
    field_simp [h3, h27, hx]; ring
  · intro t ht ht4
    have hadd4 : lattesSqrtNeg3 b t + 4 * b =
        -(t ^ 3 - 96 * b * t ^ 2 + 48 * b ^ 2 * t + 64 * b ^ 3) / (27 * t ^ 2) := by
      unfold lattesSqrtNeg3; field_simp [h27, ht]; ring
    change -(lattesSqrtNeg3 b t + 4 * b) ^ 3 / (27 * (lattesSqrtNeg3 b t) ^ 2) = lattes3 b t
    rw [hadd4]
    unfold lattesSqrtNeg3 lattes3
    field_simp [h27, h729, ht, ht4]; ring
  · intro t ht htb ht8
    have haddb : lattesSqrtNeg3 b t + b = -(t + b) * (t - 8 * b) ^ 2 / (27 * t ^ 2) := by
      unfold lattesSqrtNeg3; field_simp [h27, ht]; ring
    have hsub8 : lattesSqrtNeg3 b t - 8 * b =
        -(t ^ 3 + 228 * b * t ^ 2 + 48 * b ^ 2 * t + 64 * b ^ 3) / (27 * t ^ 2) := by
      unfold lattesSqrtNeg3; field_simp [h27, ht]; ring
    have h2add4 : lattes2 b t + 4 * b =
        (t + 4 * b) * (t ^ 3 + 228 * b * t ^ 2 + 48 * b ^ 2 * t + 64 * b ^ 3) / (64 * (t + b) ^ 3) := by
      unfold lattes2; field_simp [h64, htb]; ring
    change lattesSqrtNeg3 b t * (lattesSqrtNeg3 b t - 8 * b) ^ 3 / (64 * (lattesSqrtNeg3 b t + b) ^ 3) =
      -(lattes2 b t + 4 * b) ^ 3 / (27 * (lattes2 b t) ^ 2)
    rw [haddb, hsub8, h2add4]
    unfold lattesSqrtNeg3 lattes2
    field_simp [h27, h64, ht, htb, ht8]

end B39D_1
