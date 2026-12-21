import Mathlib.Tactic.NormNum

namespace B15A_1

def pBp : ℤ := 0xA9FB57DBA1EEA9BC3E660A909D838D726E3BF623D52620282013481D1F6E5377
def aBp : ℤ := 0x7D5A0975FC2C3057EEF67530417AFFE7FB8055C126DC5C6CE94A4B44F330B5D9
def bBp : ℤ := 0x26DC5C6CE94A4B44F330B5D9BBD77CBF958416295CF7E1CE6BCCDC18FF8C07B6
def GxBp : ℤ := 0x8BD2AEB9CB7E57CB2C4B482FFC81B7AFB9DE27E1E3BD23C23A4453BD9ACE3262
def GyBp : ℤ := 0x547EF835C3DAC4FD97F8461A14611DC9C27745132DED8E545C1D54C72F046997
def nBp : ℤ := 0xA9FB57DBA1EEA9BC3E660A909D838D718C397AA3B561A6F7901E0E82974856A7

/-- Machine-checked RFC 5639 `brainpoolP256r1` prime, Hasse bound, and base-point certificate. -/
theorem brainpoolP256r1_concrete_cert :
    pBp % 4 = 3 ∧
    (pBp + 1 - nBp) ^ 2 < 4 * pBp ∧
    (0 < GxBp ∧ GxBp < pBp ∧ 0 < GyBp ∧ GyBp < pBp) ∧
    (GyBp ^ 2 - (GxBp ^ 3 + aBp * GxBp + bBp)) % pBp = 0 := by
  unfold pBp aBp bBp GxBp GyBp nBp
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

/-- Exact divisibility form `pBp ∣ (GyBp^2 - (GxBp^3 + aBp*GxBp + bBp))`. -/
theorem brainpoolP256r1_p_dvd_gen_eq : pBp ∣ (GyBp ^ 2 - (GxBp ^ 3 + aBp * GxBp + bBp)) :=
  Int.dvd_of_emod_eq_zero brainpoolP256r1_concrete_cert.2.2.2

end B15A_1
