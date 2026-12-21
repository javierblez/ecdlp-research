import Mathlib

theorem crandall_single_fold (B c hi lo : ℤ) :
    (B - c) ∣ (hi * B + lo) - (lo + c * hi) := by
  refine ⟨hi, ?_⟩
  ring

theorem crandall_two_fold (B c hi lo carry low : ℤ)
    (hdecomp : lo + c * hi = carry * B + low) :
    (B - c) ∣ (hi * B + lo) - (low + c * carry) := by
  refine ⟨hi + carry, ?_⟩
  linear_combination hdecomp

def secpB : ℤ := 2 ^ 256
def secpC : ℤ := 2 ^ 32 + 977
def secpP : ℤ := secpB - secpC

theorem secp256k1_single_fold (hi lo : ℤ) :
    secpP ∣ (hi * secpB + lo) - (lo + secpC * hi) := by
  exact crandall_single_fold secpB secpC hi lo

theorem secp256k1_two_fold (hi lo carry low : ℤ)
    (hdecomp : lo + secpC * hi = carry * secpB + low) :
    secpP ∣ (hi * secpB + lo) - (low + secpC * carry) := by
  exact crandall_two_fold secpB secpC hi lo carry low hdecomp

def secpBN : ℕ := 2 ^ 256
def secpCN : ℕ := 2 ^ 32 + 977
def secpPN : ℕ := secpBN - secpCN

theorem secp256k1_two_stage_carry_bound
    (hi lo carry low : ℕ)
    (hhi : hi < secpBN)
    (hlo : lo < secpBN)
    (hdecomp : lo + secpCN * hi = carry * secpBN + low)
    (hlow : low < secpBN) :
    carry ≤ secpCN ∧ low + secpCN * carry < 2 * secpPN := by
  norm_num [secpBN, secpCN, secpPN] at *
  omega

theorem secp256k1_512bit_two_stage_bound
    (x carry low : ℕ)
    (hx : x < secpBN * secpBN)
    (hdecomp : x % secpBN + secpCN * (x / secpBN) = carry * secpBN + low)
    (hlow : low < secpBN) :
    carry ≤ secpCN ∧ low + secpCN * carry < 2 * secpPN := by
  have hhi : x / secpBN < secpBN := by
    norm_num [secpBN] at *
    omega
  have hlo : x % secpBN < secpBN := Nat.mod_lt x (by norm_num [secpBN])
  exact secp256k1_two_stage_carry_bound (x / secpBN) (x % secpBN)
    carry low hhi hlo hdecomp hlow
