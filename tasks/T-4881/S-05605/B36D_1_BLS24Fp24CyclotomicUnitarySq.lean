import Mathlib.Tactic.Ring

namespace B36D_1

def quadMul {R : Type*} [CommRing R] (v : R) (x y : R × R) : R × R :=
  (x.1 * y.1 + v * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def cubMul {R : Type*} [CommRing R] (t : R) (x y : R × R × R) : R × R × R :=
  (x.1 * y.1 + t * (x.2.1 * y.2.2 + x.2.2 * y.2.1),
   x.1 * y.2.1 + x.2.1 * y.1 + t * (x.2.2 * y.2.2),
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1)

/-- `BLS24` `F_{p^{24}}` Top-Layer Unitary Inversion/Squaring & `3`-`F_{p^8}` Granger-Scott
    Cyclotomic Squaring Theorem over ANY `CommRing R`. -/
theorem bls24_fp24_unitary_and_3fp8_cyclotomic_squaring {R S : Type*} [CommRing R] [CommRing S]
    (v a b : R) (hunit : a ^ 2 - v * b ^ 2 = 1)
    (t A B C sA sB sC : S)
    (hcyc : (A ^ 2 - t * B * C, t * C ^ 2 - A * B, B ^ 2 - A * C) = (sA, -sB, sC)) :
    (quadMul v (a, b) (a, -b) = (1, 0)) ∧
    (quadMul v (a, b) (a, b) = (2 * a ^ 2 - 1, 2 * a * b)) ∧
    (quadMul v (a, b) (a, b) = (1 + 2 * v * b ^ 2, 2 * a * b)) ∧
    (cubMul t (A, B, C) (A, B, C) = (3 * A ^ 2 - 2 * sA, 3 * t * C ^ 2 + 2 * sB, 3 * B ^ 2 - 2 * sC)) := by
  have hv : v * b ^ 2 = a ^ 2 - 1 := by rw [← hunit]; ring
  have ha2 : a ^ 2 = 1 + v * b ^ 2 := by rw [← hunit]; ring
  have h1 : sA = A ^ 2 - t * B * C := (congrArg Prod.fst hcyc).symm
  have h2 : -sB = t * C ^ 2 - A * B := (congrArg (fun p => p.2.1) hcyc).symm
  have h2' : sB = A * B - t * C ^ 2 := by
    calc sB = -(-sB) := (neg_neg sB).symm
      _ = -(t * C ^ 2 - A * B) := by rw [h2]
      _ = A * B - t * C ^ 2 := by ring
  have h3 : sC = B ^ 2 - A * C := (congrArg (fun p => p.2.2) hcyc).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold quadMul; dsimp only; apply Prod.ext
    · calc a * a + v * b * -b = a ^ 2 - v * b ^ 2 := by ring
        _ = 1 := hunit
    · ring
  · unfold quadMul; dsimp only; apply Prod.ext
    · calc a * a + v * b * b = a ^ 2 + v * b ^ 2 := by ring
        _ = a ^ 2 + (a ^ 2 - 1) := by rw [hv]
        _ = 2 * a ^ 2 - 1 := by ring
    · ring
  · unfold quadMul; dsimp only; apply Prod.ext
    · calc a * a + v * b * b = a ^ 2 + v * b ^ 2 := by ring
        _ = (1 + v * b ^ 2) + v * b ^ 2 := by rw [ha2]
        _ = 1 + 2 * v * b ^ 2 := by ring
    · ring
  · unfold cubMul; dsimp only
    rw [h1, h2', h3]
    apply Prod.ext <;> [ring; (apply Prod.ext <;> ring)]

end B36D_1
