import Mathlib.Algebra.Group.Defs

/-!
# R159_j0.2: MOV / Frey-Ruck ECDLP-to-FFDLP Transfer Theorem
For any bilinear map `e : G1 → G2 → GT`, if `Q = k • P`, then `e Q R = (e P R) ^ k`.
-/

theorem pairing_mov_ecdlp_transfer {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT) (P Q : G1) (R : G2) (k : ℤ)
    (hlin1 : ∀ (x : G1) (y : G2) (m : ℤ), e (m • x) y = (e x y) ^ m)
    (hQ : Q = k • P) :
    e Q R = (e P R) ^ k := by
  rw [hQ, hlin1 P R k]
