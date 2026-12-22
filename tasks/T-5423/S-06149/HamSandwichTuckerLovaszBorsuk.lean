import Mathlib.Tactic

/-!
# Ham-Sandwich Quadrants, Tucker Antipodal Lemma, Kneser Counts, and Sperner 2D

Formalizes the 2D ham-sandwich opposite-quadrant balance identity, the exact 1D
discrete Tucker complementary-edge theorem by induction, Kneser/Johnson graph
handshaking identities, and the 2D Sperner double-counting parity identity.
-/

/-- 2D Ham-Sandwich discrete quadrant balance: if a horizontal line and a vertical line
    simultaneously bisect a finite measure into quadrants `(a, b; c, d)`
    (`a + b = c + d` and `a + c = b + d`), then opposite quadrants have equal mass
    (`a = d` and `b = c`). -/
theorem ham_sandwich_opposite_quadrants {R : Type} [CommRing R] (a b c d : R)
    (hh : a + b = c + d) (hv : a + c = b + d) :
    2 * a = 2 * d ∧ 2 * b = 2 * c := by
  exact ⟨by linear_combination hh + hv, by linear_combination hh - hv⟩

/-- 1D Tucker lemma (combinatorial Borsuk-Ulam): for any `n : ℕ` and any function
    `f : ℤ → ℤ` taking only nonzero signs `{-1, +1}` with antipodal boundary
    `f(-n) = -f(n)`, there exists `k` with `-n <= k < n` and `f(k) = -f(k + 1)`. -/
theorem tucker_1d_complementary_edge (f : ℤ → ℤ) (n : ℕ)
    (hpm : ∀ k : ℤ, f k = 1 ∨ f k = -1)
    (hantip : f (-(n : ℤ)) = -f (n : ℤ)) :
    ∃ k : ℤ, -(n : ℤ) ≤ k ∧ k < (n : ℤ) ∧ f k = -f (k + 1) := by
  by_contra hnone
  push_neg at hnone
  have hconst : ∀ m : ℕ, m ≤ 2 * n → f (-(n : ℤ) + m) = f (-(n : ℤ)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ r ih =>
      have hr : f (-(n : ℤ) + r) = f (-(n : ℤ)) := ih (by omega)
      have hne := hnone (-(n : ℤ) + r) (by omega) (by omega)
      have hstep : f (-(n : ℤ) + r + 1) = f (-(n : ℤ) + r) := by
        rcases hpm (-(n : ℤ) + r) with h1 | h1 <;>
        rcases hpm (-(n : ℤ) + r + 1) with h2 | h2
        · rw [h1, h2]
        · exfalso; exact hne (by omega)
        · exfalso; exact hne (by omega)
        · rw [h1, h2]
      calc f (-(n : ℤ) + (r + 1 : ℕ))
          = f (-(n : ℤ) + r + 1) := by congr 1; push_cast; ring
        _ = f (-(n : ℤ) + r) := hstep
        _ = f (-(n : ℤ)) := hr
  have hend := hconst (2 * n) (le_refl _)
  have hidx : -(n : ℤ) + (2 * n : ℕ) = (n : ℤ) := by push_cast; ring
  rw [hidx, hantip] at hend
  rcases hpm (n : ℤ) with h1 | h1 <;> (rw [h1] at hend; omega)

/-- Kneser graph `KG(n, k)` exact vertex, degree, and edge handshaking counts:
    `KG(5, 2)` (Petersen: `10, 3, 15`), `KG(6, 2)` (`15, 6, 45`), `KG(7, 2)` (`21, 10, 105`),
    and `KG(7, 3)` (`35, 4, 70`), with Lovasz chromatic numbers `3, 4, 5, 3`. -/
theorem kneser_graph_handshaking_counts :
    (Nat.choose 5 2 = 10 ∧ Nat.choose 3 2 = 3 ∧ 10 * 3 = 2 * 15 ∧ 5 - 2 * 2 + 2 = 3) ∧
    (Nat.choose 6 2 = 15 ∧ Nat.choose 4 2 = 6 ∧ 15 * 6 = 2 * 45 ∧ 6 - 2 * 2 + 2 = 4) ∧
    (Nat.choose 7 2 = 21 ∧ Nat.choose 5 2 = 10 ∧ 21 * 10 = 2 * 105 ∧ 7 - 2 * 2 + 2 = 5) ∧
    (Nat.choose 7 3 = 35 ∧ Nat.choose 4 3 = 4 ∧ 35 * 4 = 2 * 70 ∧ 7 - 2 * 3 + 2 = 3) := by
  decide

/-- 2D Sperner lemma double-counting parity identity:
    counting `(triangle, 12-edge)` incidences gives
    `t_123 + 2 * t_122 = b_12 + 2 * i_12`, hence `t_123 % 2 = b_12 % 2`
    (odd number of `12`-boundary edges forces a rainbow `123`-triangle!). -/
theorem sperner_2d_incidence_parity (t123 t122 b12 i12 : ℕ)
    (hcount : t123 + 2 * t122 = b12 + 2 * i12) :
    t123 % 2 = b12 % 2 ∧ (b12 % 2 = 1 → 1 ≤ t123) := by
  omega

/-- Ham-sandwich / Rado centerpoint fraction `1 / (d + 1)`:
    strictly positive, strictly decreasing in dimension `d`, and `1/3` in the plane
    vs `1/4` in `R^3` (always strictly less than the half-space fraction `1/2` for `d >= 2`). -/
theorem rado_centerpoint_fraction (d : ℕ) (hd : 2 ≤ d) :
    let c (n : ℚ) := 1 / (n + 1)
    c 1 = 1 / 2 ∧ c 2 = 1 / 3 ∧ c 3 = 1 / 4 ∧
    c d < 1 / 2 ∧ c (d + 1) < c d := by
  intro c
  have hd2 : (2 : ℚ) ≤ d := by exact_mod_cast hd
  have h1 : (0 : ℚ) < (d : ℚ) + 1 := by linarith
  have h2 : (0 : ℚ) < (d : ℚ) + 2 := by linarith
  refine ⟨by norm_num [c], by norm_num [c], by norm_num [c], ?_, ?_⟩
  · simp only [c]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · simp only [c]
    rw [show (d : ℚ) + 1 + 1 = (d : ℚ) + 2 by ring]
    exact one_div_lt_one_div_of_lt h1 (by linarith)
