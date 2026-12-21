import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B14E_1

structure BilinearPairing (G1 G2 M : Type*) [AddCommGroup G1] [AddCommGroup G2] [CommGroup M] where
  pair : G1 → G2 → M
  zsmul_left : ∀ (a : ℤ) (P : G1) (Q : G2), pair (a • P) Q = pair P Q ^ a
  zsmul_right : ∀ (b : ℤ) (P : G1) (Q : G2), pair P (b • Q) = pair P Q ^ b

/-- Weak Boneh-Boyen (EUROCRYPT 2004) short signature pairing verification completeness:
    given public key `X = x•P2` and signature `σ` satisfying `(x + m)•σ = P1`,
    `e(σ, X + m•P2) = e(P1, P2)`. -/
theorem boneh_boyen_weak_verify {G1 G2 M : Type*}
    [AddCommGroup G1] [AddCommGroup G2] [CommGroup M]
    (e : BilinearPairing G1 G2 M) (P1 sig : G1) (P2 X : G2) (x m : ℤ)
    (hX : X = x • P2) (hsig : (x + m) • sig = P1) :
    e.pair sig (X + m • P2) = e.pair P1 P2 := by
  rw [hX, ← add_zsmul, e.zsmul_right, ← e.zsmul_left, hsig]

/-- Full randomized Boneh-Boyen (EUROCRYPT 2004) short signature pairing verification completeness:
    given public keys `X = x•P2, Y = y•P2` and signature `(σ, r)` with `(x + m + r*y)•σ = P1`,
    `e(σ, X + m•P2 + r•Y) = e(P1, P2)`. -/
theorem boneh_boyen_full_verify {G1 G2 M : Type*}
    [AddCommGroup G1] [AddCommGroup G2] [CommGroup M]
    (e : BilinearPairing G1 G2 M) (P1 sig : G1) (P2 X Y : G2) (x y m r : ℤ)
    (hX : X = x • P2) (hY : Y = y • P2) (hsig : (x + m + r * y) • sig = P1) :
    e.pair sig (X + m • P2 + r • Y) = e.pair P1 P2 := by
  rw [hX, hY, ← mul_zsmul, ← add_zsmul, ← add_zsmul, e.zsmul_right, ← e.zsmul_left, hsig]

end B14E_1
