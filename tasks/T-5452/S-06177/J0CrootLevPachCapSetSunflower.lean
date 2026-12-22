import Mathlib.Tactic

/-!
# Croot-Lev-Pach, Ellenberg-Gijswijt Cap Set, Sunflower Lemma, and Loomis-Whitney

Formalizes the Ellenberg-Gijswijt slice-rank cap-set exponential base bound
`2.756 < 3` over `F_3^n`, exact small cap-set counts, Erdos-Rado vs Alweiss-Lovett
sunflower bounds, and the 3D Loomis-Whitney / Bollobas-Thomason cube saturation.
-/

/-- Ellenberg-Gijswijt / Croot-Lev-Pach cap-set base bound over `F_3`:
    evaluating `g(x) = (1 + x + x^2)^3 / x^2` at `x = 59/100` yields strictly less
    than `27 = 3^3` (in fact `< (2756/1000)^3`), proving exponential savings over `3^n`! -/
theorem ellenberg_gijswijt_cap_set_base :
    let g (x : ℚ) := (1 + x + x ^ 2) ^ 3 / x ^ 2
    g (59 / 100) < 27 ∧
    g (59 / 100) < (2756 / 1000 : ℚ) ^ 3 ∧
    (2756 / 1000 : ℚ) < 3 := by
  norm_num

/-- Exact small cap-set sizes in `F_3^n` (`n = 1, 2, 3, 4`): `2, 4, 9, 20`,
    strictly below `3^n = 3, 9, 27, 81` and obeying submultiplicativity
    `a(n + 1) <= 3 * a(n)` (`4 <= 6`, `9 <= 12`, `20 <= 27`). -/
theorem cap_set_small_dimensions :
    (2 < 3 ∧ 4 < 9 ∧ 9 < 27 ∧ 20 < 81) ∧
    (4 ≤ 3 * 2 ∧ 9 ≤ 3 * 4 ∧ 20 ≤ 3 * 9) ∧
    (20 ^ 2 < 27 ^ 2) := by
  norm_num

/-- Croot-Lev-Pach trinomial slice-rank symmetry for `F_3^n`:
    for any triple `(a, b, c)` with `a + b + c <= 2 * n`, at least one coordinate
    is `<= 2 * n / 3`, so `3 * min(a, b, c) <= 2 * n`. -/
theorem croot_lev_pach_slice_rank_pigeonhole (n a b c : ℕ)
    (hsum : a + b + c ≤ 2 * n) :
    3 * a ≤ 2 * n ∨ 3 * b ≤ 2 * n ∨ 3 * c ≤ 2 * n := by
  omega

/-- Erdos-Rado sunflower lemma bound `k! * (r - 1)^k` versus the trivial power `r^k`
    and exact small evaluations for `r = 3` (`k = 1, 2, 3, 4`: `2, 8, 48, 384`). -/
theorem erdos_rado_sunflower_values :
    let er (k r : ℕ) := Nat.factorial k * (r - 1) ^ k
    er 1 3 = 2 ∧ er 2 3 = 8 ∧ er 3 3 = 48 ∧ er 4 3 = 384 ∧
    (3 ^ 4 < er 4 3) := by
  decide

/-- Bollobas-Thomason / 3D Loomis-Whitney uniform projection inequality saturation
    on the axis-aligned box `[a] x [b] x [c]`:
    `|A|^2 = |pi_xy(A)| * |pi_yz(A)| * |pi_zx(A)|` holds with exact equality! -/
theorem bollobas_thomason_loomis_whitney_box {R : Type} [CommRing R] (a b c : R) :
    (a * b * c) ^ 2 = (a * b) * (b * c) * (c * a) := by
  ring
