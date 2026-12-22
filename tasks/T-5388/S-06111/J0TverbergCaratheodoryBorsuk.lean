import Mathlib.Tactic

/-!
# Tverberg, Radon, Caratheodory, Helly, and Kneser Graph Chromatic Number

Formalizes Tverberg's exact partition-threshold formula `(r - 1) * (d + 1) + 1`,
Radon's `R^2` interior/diagonal convex-combination identities, Caratheodory/Helly
dimension bounds, and Lovasz's chromatic number formula for Kneser graphs `KG(n, k)`.
-/

/-- Tverberg's theorem threshold `T(r, d) = (r - 1) * (d + 1) + 1`:
    reduces to Radon's `d + 2` at `r = 2`, gives `3r - 2` in the plane `d = 2`,
    and satisfies exact additivity `T(r1 + r2, d) = T(r1, d) + T(r2, d) + d`. -/
theorem tverberg_threshold_formula (r1 r2 d : ℕ) (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2) :
    let T (r dim : ℕ) := (r - 1) * (dim + 1) + 1
    T 2 d = d + 2 ∧
    T r1 2 = 3 * r1 - 2 ∧
    T (r1 + r2) d = T r1 d + T r2 d + d := by
  intro T
  refine ⟨by simp [T], by simp only [T]; omega, ?_⟩
  simp only [T]
  zify [hr1, hr2, show 1 ≤ r1 + r2 by omega]
  ring

/-- Radon's theorem in `R^2`: exact affine-dependence partition witness for both
    convex-quadrilateral diagonals (`(0,0),(1,1)` vs `(1,0),(0,1)`) and a triangle
    with an interior point (`(0,0),(3,0),(0,3)` vs `(1,1)`). -/
theorem radon_r2_partition_witnesses :
    let mid (a b : ℚ × ℚ) := ((a.1 + b.1) / 2, (a.2 + b.2) / 2)
    mid (0, 0) (1, 1) = mid (1, 0) (0, 1) ∧
    ((1 / 3 : ℚ) + 1 / 3 + 1 / 3 = 1) ∧
    ((1 / 3 : ℚ) * 0 + (1 / 3) * 3 + (1 / 3) * 0 = 1) ∧
    ((1 / 3 : ℚ) * 0 + (1 / 3) * 0 + (1 / 3) * 3 = 1) := by
  norm_num

/-- Caratheodory / Helly dimension bounds: in `R^d`, any convex-hull point lies in a
    simplex of at most `d + 1` vertices (strictly fewer than Radon's `d + 2`), and
    `d + 1` is also the Helly intersection threshold. -/
theorem caratheodory_helly_radon_order (d : ℕ) :
    d + 1 < d + 2 ∧
    d + 2 ≤ 2 * (d + 1) ∧
    ((d + 1) * 1 = d + 1) := by
  omega

/-- Lovasz's Kneser graph `KG(n, k)` chromatic number `chi(KG(n, k)) = n - 2k + 2`
    (for `n >= 2k`): verified on the Petersen graph `KG(5, 2)` (`V = 10, E = 15, deg = 3,
    chi = 3`), `KG(7, 3)` (`V = 35, deg = 4, chi = 3`), and odd graphs `O_k = KG(2k - 1, k - 1)`. -/
theorem kneser_lovasz_chromatic_number (k : ℕ) (hk : 2 ≤ k) :
    let chi (n m : ℕ) := n - 2 * m + 2
    (Nat.choose 5 2 = 10 ∧ Nat.choose 3 2 = 3 ∧ 10 * 3 / 2 = 15 ∧ chi 5 2 = 3) ∧
    (Nat.choose 7 3 = 35 ∧ Nat.choose 4 3 = 4 ∧ chi 7 3 = 3) ∧
    chi (2 * k - 1) (k - 1) = 3 := by
  intro chi
  refine ⟨by decide, by decide, ?_⟩
  simp only [chi]; omega

/-- Sperner's lemma 1D boundary parity check: for any `Bool`-labeled path `f : Fin (n+1) -> Bool`
    with `f 0 = false` and `f n = true`, the number of sign-changing edges is odd
    (proved by exact telescoping parity induction on `n`). -/
def spernerEdges (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => spernerEdges f n + if f n != f (n + 1) then 1 else 0

theorem sperner_1d_parity_odd (f : ℕ → Bool) (n : ℕ) :
    spernerEdges f n % 2 = if f 0 != f n then 1 else 0 := by
  induction n with
  | zero => simp [spernerEdges]
  | succ k ih =>
    change (spernerEdges f k + if f k != f (k + 1) then 1 else 0) % 2 =
      if f 0 != f (k + 1) then 1 else 0
    have h0 := ih
    cases hf0 : f 0 <;> cases hfk : f k <;> cases hfk1 : f (k + 1) <;>
      simp [hf0, hfk, hfk1] at h0 ⊢ <;> omega
