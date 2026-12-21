import Mathlib.Tactic.NormNum

namespace B12A_2

def p255 : ℤ := 2 ^ 255 - 19
def dEd : ℤ := 0x52036cee2b6ffe738cc740797779e89800700a4d4141d8ab75eb4dca135978a3
def BxEd : ℤ := 0x216936d3cd6e53fec0a4e231fdd6dc5c692cc7609525a7b2c9562d608f25d51a
def ByEd : ℤ := 0x6666666666666666666666666666666666666666666666666666666666666658

/-- Machine-checked RFC 8032 `Ed25519` certificate: `d ≡ -121665/121666 (mod p)`, `By ≡ 4/5 (mod p)`,
    `Bx` even (`RFC 8032` positive sign bit), and `-Bx^2 + By^2 ≡ 1 + d*Bx^2*By^2 (mod p)`. -/
theorem ed25519_concrete_cert :
    (121666 * dEd + 121665) % p255 = 0 ∧
    (5 * ByEd - 4) % p255 = 0 ∧
    BxEd % 2 = 0 ∧
    (0 < BxEd ∧ BxEd < p255 ∧ 0 < ByEd ∧ ByEd < p255) ∧
    ((-BxEd ^ 2 + ByEd ^ 2) - (1 + dEd * BxEd ^ 2 * ByEd ^ 2)) % p255 = 0 := by
  unfold p255 dEd BxEd ByEd
  refine ⟨by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

/-- Exact divisibility form `p255 ∣ ((-BxEd^2 + ByEd^2) - (1 + dEd * BxEd^2 * ByEd^2))`. -/
theorem ed25519_p_dvd_base_eq :
    p255 ∣ ((-BxEd ^ 2 + ByEd ^ 2) - (1 + dEd * BxEd ^ 2 * ByEd ^ 2)) :=
  Int.dvd_of_emod_eq_zero ed25519_concrete_cert.2.2.2.2

end B12A_2
