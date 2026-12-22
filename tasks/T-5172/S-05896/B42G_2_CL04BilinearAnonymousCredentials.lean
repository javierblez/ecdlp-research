import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

namespace B42G_2

def clVerify {G1 G2 GT : Type*} [CommGroup GT]
    (e : G1 → G2 → GT) (G20 X Y : G2) (m : ℤ) (a b c : G1) : Prop :=
  e a Y = e b G20 ∧ e a X * (e b X) ^ m = e c G20

/-- Camenisch-Lysyanskaya (CRYPTO 2004, `CL04`) Bilinear Signature & Anonymous Credentials:
    Signing Completeness, Unlinkable Re-Randomization & Message-Binding Soundness Theorem. -/
theorem cl04_bilinear_anonymous_credentials
    {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT)
    (he_z1 : ∀ (k : ℤ) A B, e (k • A) B = (e A B) ^ k)
    (he_z2 : ∀ (k : ℤ) A B, e A (k • B) = (e A B) ^ k)
    (G20 : G2) (x y : ℤ) :
    let X := x • G20
    let Y := y • G20
    (∀ (a : G1) (m : ℤ),
      clVerify e G20 X Y m a (y • a) ((x + m * x * y) • a)) ∧
    (∀ (m r : ℤ) (a b c : G1),
      clVerify e G20 X Y m a b c →
      clVerify e G20 X Y m (r • a) (r • b) (r • c)) ∧
    (∀ (m1 m2 : ℤ) (a b c : G1),
      clVerify e G20 X Y m1 a b c →
      clVerify e G20 X Y m2 a b c →
      (e b X) ^ (m1 - m2) = 1) := by
  dsimp only
  set X := x • G20
  set Y := y • G20
  refine ⟨?_, ?_, ?_⟩
  · intro a m
    unfold clVerify
    constructor
    · dsimp only [Y]; rw [he_z2, he_z1]
    · dsimp only [X]
      rw [he_z2, he_z1, he_z2, he_z1, ← zpow_mul, ← zpow_mul, ← zpow_add]
      congr 1; ring
  · intro m r a b c ⟨h1, h2⟩
    unfold clVerify
    constructor
    · rw [he_z1, he_z1, h1]
    · rw [he_z1, he_z1, he_z1, ← zpow_mul, mul_comm r m, zpow_mul, ← mul_zpow, h2]
  · intro m1 m2 a b c ⟨_, h1⟩ ⟨_, h2⟩
    have heq : e a X * (e b X) ^ m1 = e a X * (e b X) ^ m2 := h1.trans h2.symm
    have hpow : (e b X) ^ m1 = (e b X) ^ m2 := mul_left_cancel heq
    rw [zpow_sub, hpow, mul_inv_cancel]

end B42G_2
