import Mathlib.Tactic.NormNum

namespace B20A_2

def p25519 : ℤ := 2 ^ 255 - 19
def u9 : ℤ := 9
def v9 : ℤ := 14781619447589544791020593568409986887264606134616475288964881837755586237401
def cBirat : ℤ := 0x70d9120b9f5ff9442d84f723fc03b0813a5e2c2eb482e57d3391fb5500ba81e7
def GxEd : ℤ := 0x216936d3cd6e53fec0a4e231fdd6dc5c692cc7609525a7b2c9562d608f25d51a

/-- Machine-checked concrete RFC 7748 `Curve25519` ↔ RFC 8032 `Ed25519` birational base-point
    correspondence over `p = 2^255 - 19`:
    `(9, v9) ↦ (c * 9 / v9, (9 - 1) / (9 + 1)) = (Gx_Ed, 4/5)` with `c^2 ≡ -486664 (mod p)`. -/
theorem curve25519_ed25519_birational_basepoint_cert :
    (v9 ^ 2 - (u9 ^ 3 + 486662 * u9 ^ 2 + u9)) % p25519 = 0 ∧
    (cBirat ^ 2 + 486664) % p25519 = 0 ∧
    5 * (u9 - 1) = 4 * (u9 + 1) ∧
    (cBirat * u9 - GxEd * v9) % p25519 = 0 ∧
    (121666 * (16 - 25 * GxEd ^ 2 - 25) + 121665 * 16 * GxEd ^ 2) % p25519 = 0 := by
  unfold p25519 u9 v9 cBirat GxEd
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end B20A_2
