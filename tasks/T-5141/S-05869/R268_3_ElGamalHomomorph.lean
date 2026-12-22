import Mathlib.Tactic

namespace ECDLP.R268

/-- EC-ElGamal additive ciphertext homomorphism:
    componentwise addition `(C1a + C1b, C2a + C2b)` decrypts to `Ma + Mb`. -/
theorem elgamal_homomorphic_add {G : Type*} [AddCommGroup G]
    (Ma Mb C1a C2a C1b C2b : G) (d : ℤ)
    (ha : C2a - d • C1a = Ma) (hb : C2b - d • C1b = Mb) :
    (C2a + C2b) - d • (C1a + C1b) = Ma + Mb := by
  rw [smul_add]
  have hre : (C2a + C2b) - (d • C1a + d • C1b) = (C2a - d • C1a) + (C2b - d • C1b) := by abel
  rw [hre, ha, hb]

end ECDLP.R268
