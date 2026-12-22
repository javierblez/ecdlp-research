import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B55H_1

def RKSS18 {R : Type*} [CommRing R] (x : R) : R :=
  x ^ 6 + 37 * x ^ 3 + 343

/-- Universal `KSS18` (`k = 18, j = 0, D = 3`) Complete Easy+Hard `(p^18 - 1) / r`
    Final-Exponentiation Factorization over ANY `CommRing R`. -/
theorem universal_kss18_complete_final_exp {R : Type*} [CommRing R]
    (x p : R)
    (hp21 : 21 * p = x ^ 8 + 5 * x ^ 7 + 7 * x ^ 6 + 37 * x ^ 5 + 188 * x ^ 4 +
                     259 * x ^ 3 + 343 * x ^ 2 + 1763 * x + 2401) :
    let a := x ^ 4 + 16 * x
    let Q3 := (x ^ 2 + 5 * x + 7) * ((21 * p) ^ 2 + 63 * p * a + 9 * a ^ 2) + 27 * (x ^ 6 + 11 * x ^ 3 + 18)
    (9261 * (p ^ 3 + x ^ 3 + 18) = Q3 * RKSS18 x) ∧
    (p ^ 6 - p ^ 3 + 1 = (p ^ 3 - (x ^ 3 + 19)) * (p ^ 3 + x ^ 3 + 18) + RKSS18 x) ∧
    (p ^ 18 - 1 = (p ^ 9 - 1) * (p ^ 3 + 1) * (p ^ 6 - p ^ 3 + 1)) ∧
    (9261 * (p ^ 18 - 1) = RKSS18 x * ((p ^ 9 - 1) * (p ^ 3 + 1) * ((p ^ 3 - (x ^ 3 + 19)) * Q3 + 9261))) := by
  dsimp only
  set a := x ^ 4 + 16 * x
  set Q3 := (x ^ 2 + 5 * x + 7) * ((21 * p) ^ 2 + 63 * p * a + 9 * a ^ 2) + 27 * (x ^ 6 + 11 * x ^ 3 + 18)
  have hlin : 21 * p - 3 * a = (x ^ 2 + 5 * x + 7) * RKSS18 x := by
    rw [hp21]; dsimp only [a, RKSS18]; ring
  have hcube_a : a ^ 3 + 343 * (x ^ 3 + 18) = (x ^ 6 + 11 * x ^ 3 + 18) * RKSS18 x := by
    dsimp only [a, RKSS18]; ring
  have h9261 : 9261 * (p ^ 3 + x ^ 3 + 18) = Q3 * RKSS18 x := by
    calc 9261 * (p ^ 3 + x ^ 3 + 18)
        = (21 * p - 3 * a) * ((21 * p) ^ 2 + 63 * p * a + 9 * a ^ 2) + 27 * (a ^ 3 + 343 * (x ^ 3 + 18)) := by ring
      _ = ((x ^ 2 + 5 * x + 7) * RKSS18 x) * ((21 * p) ^ 2 + 63 * p * a + 9 * a ^ 2) +
            27 * ((x ^ 6 + 11 * x ^ 3 + 18) * RKSS18 x) := by rw [hlin, hcube_a]
      _ = Q3 * RKSS18 x := by dsimp only [Q3]; ring
  have hcyc : p ^ 6 - p ^ 3 + 1 = (p ^ 3 - (x ^ 3 + 19)) * (p ^ 3 + x ^ 3 + 18) + RKSS18 x := by
    unfold RKSS18; ring
  have heasy : p ^ 18 - 1 = (p ^ 9 - 1) * (p ^ 3 + 1) * (p ^ 6 - p ^ 3 + 1) := by ring
  have hhard : 9261 * (p ^ 6 - p ^ 3 + 1) = RKSS18 x * ((p ^ 3 - (x ^ 3 + 19)) * Q3 + 9261) := by
    calc 9261 * (p ^ 6 - p ^ 3 + 1)
        = (p ^ 3 - (x ^ 3 + 19)) * (9261 * (p ^ 3 + x ^ 3 + 18)) + 9261 * RKSS18 x := by rw [hcyc]; ring
      _ = (p ^ 3 - (x ^ 3 + 19)) * (Q3 * RKSS18 x) + 9261 * RKSS18 x := by rw [h9261]
      _ = RKSS18 x * ((p ^ 3 - (x ^ 3 + 19)) * Q3 + 9261) := by ring
  refine ⟨h9261, hcyc, heasy, ?_⟩
  calc 9261 * (p ^ 18 - 1)
      = (p ^ 9 - 1) * (p ^ 3 + 1) * (9261 * (p ^ 6 - p ^ 3 + 1)) := by rw [heasy]; ring
    _ = (p ^ 9 - 1) * (p ^ 3 + 1) * (RKSS18 x * ((p ^ 3 - (x ^ 3 + 19)) * Q3 + 9261)) := by rw [hhard]
    _ = RKSS18 x * ((p ^ 9 - 1) * (p ^ 3 + 1) * ((p ^ 3 - (x ^ 3 + 19)) * Q3 + 9261)) := by ring

/-- Exact Integer `KSS18` Final-Exponentiation Cofactor Canceling `343` when `RKSS18 x = 343 * r`. -/
theorem universal_kss18_int_final_exp (x p r : ℤ)
    (hr : RKSS18 x = 343 * r)
    (hp21 : 21 * p = x ^ 8 + 5 * x ^ 7 + 7 * x ^ 6 + 37 * x ^ 5 + 188 * x ^ 4 +
                     259 * x ^ 3 + 343 * x ^ 2 + 1763 * x + 2401) :
    let a := x ^ 4 + 16 * x
    let Q3 := (x ^ 2 + 5 * x + 7) * ((21 * p) ^ 2 + 63 * p * a + 9 * a ^ 2) + 27 * (x ^ 6 + 11 * x ^ 3 + 18)
    27 * (p ^ 18 - 1) = r * ((p ^ 9 - 1) * (p ^ 3 + 1) * ((p ^ 3 - (x ^ 3 + 19)) * Q3 + 9261)) := by
  dsimp only
  have hmain := (universal_kss18_complete_final_exp x p hp21).2.2.2
  rw [hr] at hmain
  have h343 : 343 * (27 * (p ^ 18 - 1)) =
      343 * (r * ((p ^ 9 - 1) * (p ^ 3 + 1) * ((p ^ 3 - (x ^ 3 + 19)) *
        ((x ^ 2 + 5 * x + 7) * ((21 * p) ^ 2 + 63 * p * (x ^ 4 + 16 * x) + 9 * (x ^ 4 + 16 * x) ^ 2) +
          27 * (x ^ 6 + 11 * x ^ 3 + 18)) + 9261))) := by
    calc 343 * (27 * (p ^ 18 - 1)) = 9261 * (p ^ 18 - 1) := by ring
      _ = _ := by rw [hmain]; ring
  exact Int.eq_of_mul_eq_mul_left (by decide : (343 : ℤ) ≠ 0) h343

end B55H_1
