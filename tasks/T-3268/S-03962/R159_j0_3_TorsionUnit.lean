import Mathlib.Algebra.Group.Defs

/-!
# R159_j0.3: Bilinear Pairing n-Torsion Root-of-Unity Containment
For any bilinear map `e : G1 → G2 → GT`, if `e 0 R = 1` and `n • P = 0`, then
`(e P R) ^ n = 1`.
-/

theorem pairing_torsion_root_of_unity {G1 G2 GT : Type*}
    [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT) (P : G1) (R : G2) (n : ℤ)
    (hlin1 : ∀ (x : G1) (y : G2) (m : ℤ), e (m • x) y = (e x y) ^ m)
    (hzero : e 0 R = 1) (hord : n • P = 0) :
    (e P R) ^ n = 1 := by
  calc (e P R) ^ n = e (n • P) R := (hlin1 P R n).symm
    _ = e 0 R := by rw [hord]
    _ = 1 := hzero
