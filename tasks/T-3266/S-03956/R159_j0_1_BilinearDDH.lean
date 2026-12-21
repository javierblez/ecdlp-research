import Mathlib.Algebra.Group.Basic

/-!
# R159_j0.1: Bilinear Pairing DDH-Exponent Transfer e(a•P, b•S) = e(P, S)^(a*b)
For any bilinear map `e : G1 → G2 → GT`, `e (a • P) (b • S) = (e P S) ^ (a * b)`.
-/

theorem pairing_bilinear_ddh {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT) (P : G1) (S : G2) (a b : ℤ)
    (hlin1 : ∀ (x : G1) (y : G2) (m : ℤ), e (m • x) y = (e x y) ^ m)
    (hlin2 : ∀ (x : G1) (y : G2) (m : ℤ), e x (m • y) = (e x y) ^ m) :
    e (a • P) (b • S) = (e P S) ^ (a * b) := by
  calc e (a • P) (b • S) = (e P (b • S)) ^ a := hlin1 P (b • S) a
    _ = ((e P S) ^ b) ^ a := by rw [hlin2 P S b]
    _ = (e P S) ^ (b * a) := (zpow_mul (e P S) b a).symm
    _ = (e P S) ^ (a * b) := by rw [Int.mul_comm b a]
