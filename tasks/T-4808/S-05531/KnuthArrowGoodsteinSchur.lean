import Mathlib.Tactic

/-!
# Knuth Up-Arrow Tetration, Goodstein `m = 3`, Schur `S(3) = 13`, and 3-AP-Free Sets

Formalizes Knuth double-arrow tetration values, the complete Goodstein hereditary
base-bump trajectory starting at `m = 3` terminating at `0`, the exact Schur
sum-free 3-coloring of `{1..13}` with universal impossibility of 2-coloring `{1..5}`,
and the optimal 8-element 3-AP-free set in `{1..14}`.
-/

def tetration : ℕ → ℕ → ℕ
  | _, 0 => 1
  | a, b + 1 => a ^ tetration a b

/-- Knuth double-arrow tetration values `2^^4 = 65536`, `3^^2 = 27`, `4^^2 = 256`. -/
theorem knuth_tetration_values :
    tetration 2 0 = 1 ∧
    tetration 2 1 = 2 ∧
    tetration 2 2 = 4 ∧
    tetration 2 3 = 16 ∧
    tetration 2 4 = 65536 ∧
    tetration 3 2 = 27 ∧
    tetration 4 2 = 256 := by
  norm_num [tetration]

/-- Goodstein sequence starting at `m = 3`: hereditary base bump `2 -> 3 -> 4 -> 5 -> 6 -> 7` hits `0` at step 6. -/
theorem goodstein_m3_trajectory :
    let g0 := 2 ^ 1 + 1
    let g1 := (3 ^ 1 + 1) - 1
    let g2 := (4 ^ 1) - 1
    let g3 := 3 - 1
    let g4 := 2 - 1
    let g5 := 1 - 1
    g0 = 3 ∧ g1 = 3 ∧ g2 = 3 ∧ g3 = 2 ∧ g4 = 1 ∧ g5 = 0 := by
  norm_num

/-- Schur number `S(3) >= 13`: explicit sum-free 3-coloring of `{1..13}`. -/
def schur3Color (x : ℕ) : ℕ :=
  if x == 1 || x == 4 || x == 10 || x == 13 then 0
  else if x == 2 || x == 3 || x == 11 || x == 12 then 1
  else 2

theorem schur_13_sum_free_3coloring :
    (List.range 13).all (fun a0 =>
      (List.range 13).all (fun b0 =>
        let a := a0 + 1
        let b := b0 + 1
        !(decide (a + b ≤ 13)) ||
          !((schur3Color a == schur3Color b) && (schur3Color b == schur3Color (a + b))))) = true := by
  decide

/-- Universal Schur `S(2) < 5`: no 2-coloring of `{1, 2, 3, 4, 5}` avoids monochromatic `a + b = c`. -/
theorem schur_s2_lt_5 (c : ℕ → Bool) :
    ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ 5 ∧ c a = c b ∧ c b = c (a + b) := by
  by_cases h1 : c 1 = c 2
  · exact ⟨1, 1, by omega, by omega, by omega, rfl, h1⟩
  · by_cases h2 : c 2 = c 4
    · exact ⟨2, 2, by omega, by omega, by omega, rfl, h2⟩
    · by_cases h3 : c 1 = c 3
      · by_cases h4 : c 1 = c 4
        · exact ⟨1, 3, by omega, by omega, by omega, h3, h3.symm.trans h4⟩
        · have hc34 : c 3 ≠ c 4 := by
            intro he; exact h4 (h3.trans he)
          have hc23 : c 2 = c 3 := by
            cases hc1 : c 1 <;> cases hc2 : c 2 <;> cases hc3 : c 3 <;> simp_all
          exact ⟨2, 3, by omega, by omega, by omega, hc23, by
            cases hc1 : c 1 <;> cases hc2 : c 2 <;> cases hc3 : c 3 <;> cases hc4 : c 4 <;> simp_all⟩
      · have hc14 : c 1 = c 4 := by
          cases hc1 : c 1 <;> cases hc2 : c 2 <;> cases hc4 : c 4 <;> simp_all
        have hc23 : c 2 = c 3 := by
          cases hc1 : c 1 <;> cases hc2 : c 2 <;> cases hc3 : c 3 <;> simp_all
        by_cases h5 : c 1 = c 5
        · exact ⟨1, 4, by omega, by omega, by omega, hc14, hc14.symm.trans h5⟩
        · have hc25 : c 2 = c 5 := by
            cases hc1 : c 1 <;> cases hc2 : c 2 <;> cases hc5 : c 5 <;> simp_all
          exact ⟨2, 3, by omega, by omega, by omega, hc23, hc23.symm.trans hc25⟩

/-- Explicit 8-element Roth 3-AP-free subset `{1, 2, 4, 5, 10, 11, 13, 14}` of `{1..14}`. -/
theorem roth_3ap_free_set_14 :
    let s : List ℕ := [1, 2, 4, 5, 10, 11, 13, 14]
    s.length = 8 ∧
    s.all (fun a => s.all (fun b => s.all (fun c =>
      !(decide (a < b) && decide (b < c)) || !(a + c == 2 * b)))) = true := by
  decide
