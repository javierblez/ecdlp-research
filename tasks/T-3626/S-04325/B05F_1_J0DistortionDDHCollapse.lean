import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Ring

namespace B05F_1

/-- Abstract bilinear pairing `e : G → G → M` with multiplicative bilinearity in both arguments. -/
structure BilinPairing (G M : Type*) [AddCommGroup G] [CommMonoid M] where
  pair : G → G → M
  add_left : ∀ P1 P2 Q, pair (P1 + P2) Q = pair P1 Q * pair P2 Q
  add_right : ∀ P Q1 Q2, pair P (Q1 + Q2) = pair P Q1 * pair P Q2
  nsmul_left : ∀ (a : ℕ) (P Q : G), pair (a • P) Q = (pair P Q) ^ a
  nsmul_right : ∀ (b : ℕ) (P Q : G), pair P (b • Q) = (pair P Q) ^ b

/-- Distortion-map DDH collapse (Joux-Nguyen / Verheul on supersingular `j = 0`):
    given endomorphism `φ` commuting with scalar multiplication,
    `e(a•P, φ(b•P)) = e(P, φ(P))^(a*b) = e((a*b)•P, φ(P))`. -/
theorem distortion_ddh_collapse {G M : Type*} [AddCommGroup G] [CommMonoid M]
    (E : BilinPairing G M) (phi : G → G)
    (hphi : ∀ (k : ℕ) (P : G), phi (k • P) = k • phi P)
    (P : G) (a b : ℕ) :
    E.pair (a • P) (phi (b • P)) = E.pair ((a * b) • P) (phi P) := by
  rw [hphi b P, E.nsmul_left a, E.nsmul_right b, ← pow_mul, mul_comm b a, ← E.nsmul_left (a * b)]

/-- Joux 1-round tripartite Diffie-Hellman key agreement: all three parties derive
    the identical shared key `e(P, Q)^(a*b*c)`. -/
theorem joux_tripartite_dh {G M : Type*} [AddCommGroup G] [CommMonoid M]
    (E : BilinPairing G M) (P Q : G) (a b c : ℕ) :
    (E.pair (b • P) (c • Q)) ^ a = (E.pair P Q) ^ (a * b * c) ∧
    (E.pair (a • P) (c • Q)) ^ b = (E.pair P Q) ^ (a * b * c) ∧
    (E.pair (a • P) (b • Q)) ^ c = (E.pair P Q) ^ (a * b * c) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [E.nsmul_left, E.nsmul_right, ← pow_mul, ← pow_mul]
    congr 1; ring
  · rw [E.nsmul_left, E.nsmul_right, ← pow_mul, ← pow_mul]
    congr 1; ring
  · rw [E.nsmul_left, E.nsmul_right, ← pow_mul, ← pow_mul]
    congr 1; ring

/-- BLS signature verification & 2-party same-message multi-signature aggregation:
    `e(d1•H + d2•H, P) = e(H, d1•P + d2•P)`. -/
theorem bls_multisig_verify {G M : Type*} [AddCommGroup G] [CommMonoid M]
    (E : BilinPairing G M) (H P : G) (d1 d2 : ℕ) :
    E.pair (d1 • H + d2 • H) P = E.pair H (d1 • P + d2 • P) := by
  rw [E.add_left, E.add_right, E.nsmul_left, E.nsmul_left, E.nsmul_right, E.nsmul_right]

end B05F_1
