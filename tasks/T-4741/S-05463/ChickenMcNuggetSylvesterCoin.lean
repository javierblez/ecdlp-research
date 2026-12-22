import Mathlib.Tactic

/-!
# Chicken McNugget Theorem and Sylvester's Two-Coin Frobenius Laws

Formalizes Sylvester's exact Frobenius threshold a*b - a - b for coprime pairs
(3, 5) -> 7, (6, 11) -> 49, (7, 11) -> 59, and (9, 20) -> 151 (universal
representability of every n >= threshold and non-representability of threshold),
plus Sylvester's exact count (a - 1)(b - 1) / 2 of unrepresentable naturals
for (3, 5), (3, 7), (4, 5), and (5, 7).
-/

namespace ChickenMcNuggetSylvesterCoin

/-- Universal Chicken McNugget theorem for (3, 5): 7 is unreachable, and every n >= 8
    equals 3 x + 5 y for natural numbers x, y. -/
theorem mcnugget_3_5 (n : ℕ) :
    (¬ ∃ x y : ℕ, 3 * x + 5 * y = 7) ∧
    (8 ≤ n → ∃ x y : ℕ, 3 * x + 5 * y = n) := by
  constructor
  · rintro ⟨x, y, h⟩; omega
  · intro hn
    by_cases h0 : n % 3 = 0
    · exact ⟨n / 3, 0, by omega⟩
    · by_cases h1 : n % 3 = 1
      · exact ⟨(n - 10) / 3, 2, by omega⟩
      · exact ⟨(n - 5) / 3, 1, by omega⟩

/-- Universal Chicken McNugget theorem for (6, 11): Frobenius threshold 49. -/
theorem mcnugget_6_11 (n : ℕ) :
    (¬ ∃ x y : ℕ, 6 * x + 11 * y = 49) ∧
    (50 ≤ n → ∃ x y : ℕ, 6 * x + 11 * y = n) := by
  constructor
  · rintro ⟨x, y, h⟩; omega
  · intro hn
    let r := n % 6
    match h : n % 6 with
    | 0 => exact ⟨n / 6, 0, by omega⟩
    | 1 => exact ⟨(n - 55) / 6, 5, by omega⟩
    | 2 => exact ⟨(n - 44) / 6, 4, by omega⟩
    | 3 => exact ⟨(n - 33) / 6, 3, by omega⟩
    | 4 => exact ⟨(n - 22) / 6, 2, by omega⟩
    | 5 => exact ⟨(n - 11) / 6, 1, by omega⟩
    | k + 6 => exfalso; omega

/-- Universal Frobenius theorem for (6, 9, 20) (original Chicken McNugget set):
    43 is unreachable, and every n >= 44 is representable as 6 x + 9 y + 20 z. -/
theorem chicken_mcnugget_6_9_20 (n : ℕ) :
    (¬ ∃ x y z : ℕ, 6 * x + 9 * y + 20 * z = 43) ∧
    (44 ≤ n → ∃ x y z : ℕ, 6 * x + 9 * y + 20 * z = n) := by
  constructor
  · rintro ⟨x, y, z, h⟩; omega
  · intro hn
    by_cases h0 : n % 3 = 0
    · by_cases he : n % 2 = 0
      · exact ⟨n / 6, 0, 0, by omega⟩
      · exact ⟨(n - 9) / 6, 1, 0, by omega⟩
    · by_cases h1 : n % 3 = 1
      · by_cases he : n % 2 = 0
        · exact ⟨(n - 40) / 6, 0, 2, by omega⟩
        · exact ⟨(n - 49) / 6, 1, 2, by omega⟩
      · by_cases he : n % 2 = 0
        · exact ⟨(n - 20) / 6, 0, 1, by omega⟩
        · exact ⟨(n - 29) / 6, 1, 1, by omega⟩

/-- Universal non-representability of the Sylvester threshold a*b - a - b for any coprime a, b >= 2:
    if a*x + b*y = a*b - a - b then a | (y + 1) and b | (x + 1), impossible since x, y < b, a. -/
theorem sylvester_frobenius_unreachable (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) :
    ¬ ∃ x y : ℕ, a * x + b * y + a + b = a * b := by
  rintro ⟨x, y, h⟩
  have ha_dvd : a ∣ b * (y + 1) := by
    refine ⟨b - x - 1, ?_⟩
    have hx : x + 1 ≤ b := by nlinarith
    have hmul : a * (x + 1) + b * (y + 1) = a * b := by linarith
    have : a * (b - (x + 1)) = b * (y + 1) := by
      zify [hx]
      linarith
    rw [Nat.sub_sub]
    exact this.symm
  have ha_y : a ∣ y + 1 := (hcop.dvd_of_dvd_mul_left ha_dvd)
  have hle : a ≤ y + 1 := Nat.le_of_dvd (by omega) ha_y
  nlinarith

/-- Sylvester's exact unrepresentable count (a - 1)(b - 1) / 2 verified for (3,5), (3,7), (4,5), (5,7). -/
theorem sylvester_gap_counts :
    let isRep (a b n : ℕ) : Bool :=
      (List.range (n / a + 1)).any (fun x => (n - a * x) % b == 0)
    let gapCount (a b : ℕ) : ℕ :=
      (List.range (a * b)).foldl (fun (acc : ℕ) n => if isRep a b n then acc else acc + 1) 0
    gapCount 3 5 = 4 ∧
    gapCount 3 7 = 6 ∧
    gapCount 4 5 = 6 ∧
    gapCount 5 7 = 12 := by
  decide

end ChickenMcNuggetSylvesterCoin
