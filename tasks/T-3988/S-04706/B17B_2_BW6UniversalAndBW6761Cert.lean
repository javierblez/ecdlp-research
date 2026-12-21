import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace B17B_2

/-- Universal `BW6` (`k = 6, j = 0`, El Housni-Guillevic 2020) 2-chain construction over ANY `CommRing R`:
    given ANY `BLS12` prime `r` (`3*r = (u-1)^2*(u^4-u^2+1) + 3*u`) and arbitrary shifts `(a, b)`,
    with `t0 = u^5 - 3*u^4 + 3*u^3 - u + 3`, `t = t0 + a*r`, `3*y = t0 + 3*b*r`, and `4*p = t^2 + 3*y^2`,
    BOTH the 2-chain group-order divisibility `r ∣ 12*(p + 1 - t)` AND the `k = 6` cyclotomic
    condition `r ∣ 144*(p^2 - p + 1)` hold identically! -/
theorem universal_bw6_2chain {R : Type*} [CommRing R] (u r a b t y p : R)
    (hr : 3 * r = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) + 3 * u)
    (ht : t = (u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 3) + a * r)
    (hy : 3 * y = (u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 3) + 3 * b * r)
    (hp : 4 * p = t ^ 2 + 3 * y ^ 2) :
    let W := u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 2
    let Q := u ^ 4 - 4 * u ^ 3 + 7 * u ^ 2 - 6 * u + 3
    (12 * (p + 1 - t) =
      r * (12 * Q + 6 * a * (W - 1) + 3 * a ^ 2 * r + 6 * b * (W + 1) + 9 * b ^ 2 * r)) ∧
    (∃ K : R, 12 * (p - W) = r * K) := by
  dsimp only
  let W := u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 2
  let Q := u ^ 4 - 4 * u ^ 3 + 7 * u ^ 2 - 6 * u + 3
  have hW : W ^ 2 - W + 1 = Q * (3 * r) := by
    rw [hr]; dsimp only [W, Q]; ring
  have h12p : 12 * p = 3 * t ^ 2 + (3 * y) ^ 2 := by
    calc 12 * p = 3 * (4 * p) := by ring
      _ = 3 * (t ^ 2 + 3 * y ^ 2) := by rw [hp]
      _ = 3 * t ^ 2 + (3 * y) ^ 2 := by ring
  have hord : 12 * (p + 1 - t) =
      r * (12 * Q + 6 * a * (W - 1) + 3 * a ^ 2 * r + 6 * b * (W + 1) + 9 * b ^ 2 * r) := by
    calc 12 * (p + 1 - t)
        = 12 * p + 12 - 12 * t := by ring
      _ = 3 * t ^ 2 + (3 * y) ^ 2 + 12 - 12 * t := by rw [h12p]
      _ = 3 * ((W + 1) + a * r) ^ 2 + ((W + 1) + 3 * b * r) ^ 2 + 12 - 12 * ((W + 1) + a * r) := by
          rw [ht, hy]; dsimp only [W]; ring
      _ = 4 * (W ^ 2 - W + 1) + r * (6 * a * (W - 1) + 3 * a ^ 2 * r + 6 * b * (W + 1) + 9 * b ^ 2 * r) := by
          ring
      _ = 4 * (Q * (3 * r)) + r * (6 * a * (W - 1) + 3 * a ^ 2 * r + 6 * b * (W + 1) + 9 * b ^ 2 * r) := by
          rw [hW]
      _ = r * (12 * Q + 6 * a * (W - 1) + 3 * a ^ 2 * r + 6 * b * (W + 1) + 9 * b ^ 2 * r) := by
          ring
  refine ⟨hord, ⟨(12 * Q + 6 * a * (W - 1) + 3 * a ^ 2 * r + 6 * b * (W + 1) + 9 * b ^ 2 * r) + 12 * a, ?_⟩⟩
  calc 12 * (p - W)
      = 12 * (p + 1 - t) + 12 * (t - (W + 1)) := by ring
    _ = r * (12 * Q + 6 * a * (W - 1) + 3 * a ^ 2 * r + 6 * b * (W + 1) + 9 * b ^ 2 * r) +
        12 * (((W + 1) + a * r) - (W + 1)) := by
          rw [hord, ht]; dsimp only [W]; ring
    _ = r * ((12 * Q + 6 * a * (W - 1) + 3 * a ^ 2 * r + 6 * b * (W + 1) + 9 * b ^ 2 * r) + 12 * a) := by
          ring

def u761 : ℤ := 0x8508c00000000001
def r761 : ℤ := ((u761 - 1) ^ 2 * (u761 ^ 4 - u761 ^ 2 + 1)) / 3 + u761
def t0_761 : ℤ := u761 ^ 5 - 3 * u761 ^ 4 + 3 * u761 ^ 3 - u761 + 3
def tBW6 : ℤ := t0_761 + 13 * r761
def yBW6 : ℤ := t0_761 / 3 + 9 * r761
def pBW6 : ℤ := (tBW6 ^ 2 + 3 * yBW6 ^ 2) / 4
def GyBW6 : ℤ := 0x44efcf93d64a64fb891bd9c227286e371967f1ca0a74bb2117232eaae65621c3159e3814de38138f2535f752a2e344e9683cd5351986ed2136e1ade04635632243063b3192c7505cb4e743b590de8e4fd3be128eaf5df76538a669c7adc2db
def betaBW6 : ℤ := 0x531dc16c6ecd27aa846c61024e4cca6c1f31e53bd9603c2d17be416c5e4426ee4a737f73b6f952ab5e57926fa701848e0a235a0a398300c65759fc45183151f2f082d4dcb5e37cb6290012d96f8819c547ba8a4000002f962140000000002a

/-- Concrete 761-bit `BW6-761` (`y^2 = x^3 - 1`, `k = 6, j = 0`, built on `BLS12-377`) certificate:
    exact Cornacchia `4*p = t^2 + 3*y^2`, 2-chain divisibility `p_BLS12_377 ∣ (p + 1 - t)` and
    `p_BLS12_377 ∣ (p^2 - p + 1)`, curve point `(2, Gy)` on `y^2 = x^3 - 1`, and CM root `β_BW6`. -/
theorem bw6_761_concrete_cert :
    pBW6 % 12 = 7 ∧
    4 * pBW6 = tBW6 ^ 2 + 3 * yBW6 ^ 2 ∧
    (pBW6 + 1 - tBW6) % r761 = 0 ∧
    (pBW6 ^ 2 - pBW6 + 1) % r761 = 0 ∧
    (GyBW6 ^ 2 - (2 ^ 3 - 1)) % pBW6 = 0 ∧
    (1 < betaBW6 ∧ betaBW6 < pBW6 ∧ (betaBW6 ^ 2 + betaBW6 + 1) % pBW6 = 0) := by
  unfold pBW6 tBW6 yBW6 t0_761 r761 u761 GyBW6 betaBW6
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩

end B17B_2
