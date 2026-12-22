import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B55H_2

def RKSS36 {R : Type*} [CommRing R] (x : R) : R :=
  x ^ 12 + 683 * x ^ 6 + 117649

/-- Universal `KSS36` (`k = 36, j = 0, D = 3`, 256-bit security) Complete Easy+Hard `(p^36 - 1) / r`
    Final-Exponentiation Factorization over ANY `CommRing R`. -/
theorem universal_kss36_complete_final_exp {R : Type*} [CommRing R]
    (x p : R)
    (hp : 28749 * p = x ^ 14 - 4 * x ^ 13 + 7 * x ^ 12 + 683 * x ^ 8 - 2510 * x ^ 7 +
                      4781 * x ^ 6 + 117649 * x ^ 2 - 386569 * x + 823543) :
    let a1 := 2 * x ^ 7 + 757 * x
    let a2 := 8 * x ^ 8 + 2769 * x ^ 2
    let Q1 := x ^ 2 - 4 * x + 7
    let Q2 := 111 * (259 * p + a1) * Q1 + 12321 * (4 * x ^ 2)
    let K2 : R := 455877
    let C6 : R := K2 ^ 3 * 161061481
    let Q6 := ((1813 * p ^ 2) ^ 2 + (1813 * p ^ 2) * a2 + a2 ^ 2) * (K2 ^ 2 * Q2) +
              K2 ^ 3 * (512 * x ^ 12 + 181952 * x ^ 6 - 492840)
    (C6 * (37 * p ^ 6 - (x ^ 6 + 360)) = Q6 * RKSS36 x) ∧
    (1369 * (p ^ 12 - p ^ 6 + 1) = (37 * p ^ 6 + (x ^ 6 + 323)) * (37 * p ^ 6 - (x ^ 6 + 360)) + RKSS36 x) ∧
    (p ^ 36 - 1 = (p ^ 18 - 1) * (p ^ 6 + 1) * (p ^ 12 - p ^ 6 + 1)) ∧
    ((1369 * C6) * (p ^ 36 - 1) =
      RKSS36 x * ((p ^ 18 - 1) * (p ^ 6 + 1) * ((37 * p ^ 6 + (x ^ 6 + 323)) * Q6 + C6))) := by
  dsimp only
  set a1 := 2 * x ^ 7 + 757 * x
  set a2 := 8 * x ^ 8 + 2769 * x ^ 2
  set Q1 := x ^ 2 - 4 * x + 7
  set Q2 := 111 * (259 * p + a1) * Q1 + 12321 * (4 * x ^ 2)
  set K2 : R := 455877
  set C6 : R := K2 ^ 3 * 161061481
  set Q6 := ((1813 * p ^ 2) ^ 2 + (1813 * p ^ 2) * a2 + a2 ^ 2) * (K2 ^ 2 * Q2) +
            K2 ^ 3 * (512 * x ^ 12 + 181952 * x ^ 6 - 492840)
  have hs1 : 111 * (259 * p - a1) = Q1 * RKSS36 x := by
    have h1 : 111 * (259 * p - a1) = 28749 * p - 111 * a1 := by ring
    rw [h1, hp]; dsimp only [a1, Q1, RKSS36]; ring
  have hrem2 : a1 ^ 2 - 37 * a2 = 4 * x ^ 2 * RKSS36 x := by
    dsimp only [a1, a2, RKSS36]; ring
  have hs2 : K2 * (1813 * p ^ 2 - a2) = Q2 * RKSS36 x := by
    calc K2 * (1813 * p ^ 2 - a2)
        = 111 * (259 * p + a1) * (111 * (259 * p - a1)) + 12321 * (a1 ^ 2 - 37 * a2) := by
            dsimp only [K2]; ring
      _ = 111 * (259 * p + a1) * (Q1 * RKSS36 x) + 12321 * (4 * x ^ 2 * RKSS36 x) := by
            rw [hs1, hrem2]
      _ = Q2 * RKSS36 x := by dsimp only [Q2]; ring
  have hrem6 : a2 ^ 3 - 161061481 * (x ^ 6 + 360) = (512 * x ^ 12 + 181952 * x ^ 6 - 492840) * RKSS36 x := by
    dsimp only [a2, RKSS36]; ring
  have hs6 : C6 * (37 * p ^ 6 - (x ^ 6 + 360)) = Q6 * RKSS36 x := by
    calc C6 * (37 * p ^ 6 - (x ^ 6 + 360))
        = ((1813 * p ^ 2) ^ 2 + (1813 * p ^ 2) * a2 + a2 ^ 2) * K2 ^ 2 * (K2 * (1813 * p ^ 2 - a2)) +
            K2 ^ 3 * (a2 ^ 3 - 161061481 * (x ^ 6 + 360)) := by dsimp only [C6]; ring
      _ = ((1813 * p ^ 2) ^ 2 + (1813 * p ^ 2) * a2 + a2 ^ 2) * K2 ^ 2 * (Q2 * RKSS36 x) +
            K2 ^ 3 * ((512 * x ^ 12 + 181952 * x ^ 6 - 492840) * RKSS36 x) := by rw [hs2, hrem6]
      _ = Q6 * RKSS36 x := by dsimp only [Q6]; ring
  have hcyc : 1369 * (p ^ 12 - p ^ 6 + 1) =
      (37 * p ^ 6 + (x ^ 6 + 323)) * (37 * p ^ 6 - (x ^ 6 + 360)) + RKSS36 x := by
    unfold RKSS36; ring
  have heasy : p ^ 36 - 1 = (p ^ 18 - 1) * (p ^ 6 + 1) * (p ^ 12 - p ^ 6 + 1) := by ring
  have hhard : (1369 * C6) * (p ^ 12 - p ^ 6 + 1) =
      RKSS36 x * ((37 * p ^ 6 + (x ^ 6 + 323)) * Q6 + C6) := by
    calc (1369 * C6) * (p ^ 12 - p ^ 6 + 1)
        = (37 * p ^ 6 + (x ^ 6 + 323)) * (C6 * (37 * p ^ 6 - (x ^ 6 + 360))) + C6 * RKSS36 x := by
            rw [mul_comm 1369 C6, mul_assoc, hcyc]; ring
      _ = (37 * p ^ 6 + (x ^ 6 + 323)) * (Q6 * RKSS36 x) + C6 * RKSS36 x := by rw [hs6]
      _ = RKSS36 x * ((37 * p ^ 6 + (x ^ 6 + 323)) * Q6 + C6) := by ring
  refine ⟨hs6, hcyc, heasy, ?_⟩
  calc (1369 * C6) * (p ^ 36 - 1)
      = (p ^ 18 - 1) * (p ^ 6 + 1) * ((1369 * C6) * (p ^ 12 - p ^ 6 + 1)) := by rw [heasy]; ring
    _ = (p ^ 18 - 1) * (p ^ 6 + 1) * (RKSS36 x * ((37 * p ^ 6 + (x ^ 6 + 323)) * Q6 + C6)) := by rw [hhard]
    _ = RKSS36 x * ((p ^ 18 - 1) * (p ^ 6 + 1) * ((37 * p ^ 6 + (x ^ 6 + 323)) * Q6 + C6)) := by ring

end B55H_2
