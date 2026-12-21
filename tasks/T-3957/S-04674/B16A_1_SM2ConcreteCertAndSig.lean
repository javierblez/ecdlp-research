import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.Defs

namespace B16A_1

def pSM2 : ℤ := 0xFFFFFFFEFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000FFFFFFFFFFFFFFFF
def bSM2 : ℤ := 0x28E9FA9E9D9F5E344D5A9E4BCF6509A7F39789F515AB8F92DDBCBD414D940E93
def nSM2 : ℤ := 0xFFFFFFFEFFFFFFFFFFFFFFFFFFFFFFFF7203DF6B21C6052B53BBF40939D54123
def GxSM2 : ℤ := 0x32C4AE2C1F1981195F9904466A39C9948FE30BBFF2660BE1715A4589334C74C7
def GySM2 : ℤ := 0xBC3736A2F4F6779C59BDCEE36B692153D0A9877CC62A474002DF32E52139F0A0

/-- Machine-checked GM/T 0003.2 `SM2` (`sm2p256v1`) Solinas prime identity, generator on
    `y^2 = x^3 - 3*x + b (mod p)`, `p % 12 = 11`, and non-singular discriminant. -/
theorem sm2_concrete_cert :
    pSM2 = 2 ^ 256 - 2 ^ 224 - 2 ^ 96 + 2 ^ 64 - 1 ∧
    pSM2 % 12 = 11 ∧
    (GySM2 ^ 2 - (GxSM2 ^ 3 - 3 * GxSM2 + bSM2)) % pSM2 = 0 ∧
    (4 * (-3 : ℤ) ^ 3 + 27 * bSM2 ^ 2) % pSM2 ≠ 0 ∧
    nSM2 < pSM2 := by
  unfold pSM2 bSM2 nSM2 GxSM2 GySM2
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Universal SM2 signature verification & nonce-reuse key-extraction algebra over ANY
    commutative ring `R` and `R`-module `G`:
    1. If `(1 + d) * s = k - r * d` (cleared-denominator SM2 signing equation `s = (1+d)⁻¹(k - r*d)`),
       then `s • P + (r + s) • (d • P) = k • P` (SM2 verifier recomputes `R = k • P`).
    2. If the same nonce `k` signs two messages yielding `(r1, s1)` and `(r2, s2)`, then
       `(s1 - s2 + r1 - r2) * d = s2 - s1` (exact linear recovery of secret key `d`). -/
theorem sm2_signature_verify_and_nonce_reuse {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (P : G) (d k r s r1 s1 r2 s2 : R)
    (hsig : (1 + d) * s = k - r * d)
    (h1 : (1 + d) * s1 = k - r1 * d)
    (h2 : (1 + d) * s2 = k - r2 * d) :
    (s • P + (r + s) • (d • P) = k • P) ∧
    ((s1 - s2 + r1 - r2) * d = s2 - s1) := by
  constructor
  · rw [smul_smul, ← add_smul]
    congr 1
    have hlin : s + (r + s) * d = (1 + d) * s + r * d := by ring
    rw [hlin, hsig]
    ring
  · have hsub : (1 + d) * s1 - (1 + d) * s2 = (k - r1 * d) - (k - r2 * d) := by rw [h1, h2]
    calc (s1 - s2 + r1 - r2) * d
        = ((1 + d) * s1 - (1 + d) * s2) - ((k - r1 * d) - (k - r2 * d)) + (s2 - s1) := by ring
      _ = s2 - s1 := by rw [hsub]; ring

end B16A_1
