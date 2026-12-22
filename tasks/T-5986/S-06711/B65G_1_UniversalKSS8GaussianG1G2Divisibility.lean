import Mathlib.Tactic.Ring

namespace B65G_1

def rKSS8 (x : ℤ) : ℤ := x ^ 4 - 8 * x ^ 2 + 25
def tKSS8 (x : ℤ) : ℤ := 2 * x ^ 3 - 11 * x + 15
def yKSS8 (x : ℤ) : ℤ := x ^ 3 + 5 * x ^ 2 + 2 * x - 20
def pKSS8 (x : ℤ) : ℤ := x ^ 6 + 2 * x ^ 5 - 3 * x ^ 4 + 8 * x ^ 3 - 15 * x ^ 2 - 82 * x + 125

/-- Universal `KSS8` (`k = 8, j = 1728, D = 1`) Exact Gaussian `G_1`/`G_2`, `Φ_8` & `F_{p^2}` Quartic-Twist Theorem. -/
theorem universal_kss8_gaussian_g1_g2_divisibility (x : ℤ) :
    (tKSS8 x) ^ 2 + (yKSS8 x) ^ 2 = 5 * pKSS8 x ∧
    pKSS8 x + 180 - 12 * tKSS8 x = (x ^ 2 + 2 * x + 5) * rKSS8 x ∧
    rKSS8 x ∣ ((pKSS8 x) ^ 4 + 180 ^ 4) ∧
    rKSS8 x ∣ (((tKSS8 x) ^ 2 - (yKSS8 x) ^ 2) ^ 2 + (2 * tKSS8 x * yKSS8 x + 900) ^ 2) := by
  have hcm : (tKSS8 x) ^ 2 + (yKSS8 x) ^ 2 = 5 * pKSS8 x := by
    unfold tKSS8 yKSS8 pKSS8; ring
  have hg1 : pKSS8 x + 180 - 12 * tKSS8 x = (x ^ 2 + 2 * x + 5) * rKSS8 x := by
    unfold pKSS8 tKSS8 rKSS8; ring
  have hphi8 : rKSS8 x ∣ ((pKSS8 x) ^ 4 + 180 ^ 4) := by
    set r := rKSS8 x
    set q := x ^ 2 + 2 * x + 5
    set rem := 24 * x ^ 3 - 132 * x
    have hp : pKSS8 x = q * r + rem := by unfold pKSS8 r rKSS8 q rem; ring
    have hrem : rem ^ 4 + 180 ^ 4 =
        r * (331776 * x ^ 8 - 4644864 * x ^ 6 + 14764032 * x ^ 4 + 13436928 * x ^ 2 + 41990400) := by
      unfold r rKSS8 rem; ring
    rw [hp]
    refine ⟨q ^ 4 * r ^ 3 + 4 * q ^ 3 * r ^ 2 * rem + 6 * q ^ 2 * r * rem ^ 2 + 4 * q * rem ^ 3 +
            (331776 * x ^ 8 - 4644864 * x ^ 6 + 14764032 * x ^ 4 + 13436928 * x ^ 2 + 41990400), ?_⟩
    calc (q * r + rem) ^ 4 + 180 ^ 4
        = r * (q ^ 4 * r ^ 3 + 4 * q ^ 3 * r ^ 2 * rem + 6 * q ^ 2 * r * rem ^ 2 + 4 * q * rem ^ 3) +
          (rem ^ 4 + 180 ^ 4) := by ring
      _ = r * (q ^ 4 * r ^ 3 + 4 * q ^ 3 * r ^ 2 * rem + 6 * q ^ 2 * r * rem ^ 2 + 4 * q * rem ^ 3 +
               (331776 * x ^ 8 - 4644864 * x ^ 6 + 14764032 * x ^ 4 + 13436928 * x ^ 2 + 41990400)) := by
            rw [hrem]; ring
  have hg2 : rKSS8 x ∣ (((tKSS8 x) ^ 2 - (yKSS8 x) ^ 2) ^ 2 + (2 * tKSS8 x * yKSS8 x + 900) ^ 2) := by
    set r := rKSS8 x
    set q1 := 3 * x ^ 2 - 10 * x - 49
    set q2 := 4 * x ^ 2 + 20 * x + 18
    set u := -150 * x ^ 2 + 1050
    have hre : (tKSS8 x) ^ 2 - (yKSS8 x) ^ 2 = q1 * r + u := by unfold tKSS8 yKSS8 r rKSS8 q1 u; ring
    have him : 2 * tKSS8 x * yKSS8 x + 900 = q2 * r + (-u + 900) := by unfold tKSS8 yKSS8 r rKSS8 q2 u; ring
    have hrem : u ^ 2 + (-u + 900) ^ 2 = r * 45000 := by unfold r rKSS8 u; ring
    rw [hre, him]
    refine ⟨q1 ^ 2 * r + 2 * q1 * u + q2 ^ 2 * r + 2 * q2 * (-u + 900) + 45000, ?_⟩
    calc (q1 * r + u) ^ 2 + (q2 * r + (-u + 900)) ^ 2
        = r * (q1 ^ 2 * r + 2 * q1 * u + q2 ^ 2 * r + 2 * q2 * (-u + 900)) + (u ^ 2 + (-u + 900) ^ 2) := by ring
      _ = r * (q1 ^ 2 * r + 2 * q1 * u + q2 ^ 2 * r + 2 * q2 * (-u + 900) + 45000) := by rw [hrem]; ring
  exact ⟨hcm, hg1, hphi8, hg2⟩

end B65G_1
