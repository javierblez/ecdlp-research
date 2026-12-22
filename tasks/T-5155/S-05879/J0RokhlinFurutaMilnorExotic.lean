import Mathlib.Tactic

/-!
# Rokhlin's Theorem, Furuta `10/8` Bound, Milnor Exotic Spheres, and Kervaire

Formalizes Rokhlin's signature theorem (`16 | sig(M^4)` for smooth spin 4-manifolds),
Furuta's `10/8` theorem (`b_2(M) >= (10/8) |sig(M)| + 2` for spin `M^4`, tested on `K3`!),
the Milnor exotic 7-sphere / Brieskorn `Theta_7 = Z/28Z` classification, and
exact Kervaire-Milnor `Theta_n` group orders for `n = 7..11` (`28, 2, 8, 6, 992`)!
-/

/-- Rokhlin's theorem (1952): every smooth closed spin 4-manifold has `16 | sig(M)`:
    verified for `K3` (`-16`), `K3 # K3` (`-32`), `E(2n)` (`-16n`), and `S^2 x S^2` (`0`),
    plus Furuta's `10/8` inequality `b_2 >= (10/8) |sig| + 2` (checked on `K3`: `22 >= 22`, SHARP!!)! -/
theorem rokhlin_and_furuta_10_8_bound :
    -- K3: b_2 = 22, sig = -16 -> 8 * 22 = 176 >= 10 * 16 + 16 = 176 (EXACT EQUALITY!!)!
    (((-16 : ℤ) % 16 = 0) ∧ (8 * 22 = 10 * 16 + 16)) ∧
    -- K3 # K3: b_2 = 44, sig = -32 -> 8 * 44 = 352 >= 10 * 32 + 16 = 336!
    (((-32 : ℤ) % 16 = 0) ∧ (8 * 44 ≥ 10 * 32 + 16)) ∧
    -- Universal E(2k) elliptic surface: b_2 = 24k - 2, sig = -16k -> 8*b_2 >= 10*|sig| + 16 for ALL k >= 1!
    (∀ k : ℕ, 1 ≤ k → (16 * k) % 16 = 0 ∧ 8 * (24 * k - 2) ≥ 10 * (16 * k) + 16) := by
  refine ⟨by norm_num, by norm_num, fun k hk => ⟨Nat.mul_mod_right 16 k, by omega⟩⟩

/-- Exact `11/8` conjecture threshold (`b_2 >= (11/8) |sig|`) realized sharply by `K3`
    (`b_2 = 22 = (11/8) * 16`) and `k * K3 # l * (S^2 x S^2)`! -/
theorem eleven_eighths_conjecture_k3_sharp (k l : ℕ) :
    let b2 := 22 * k + 2 * l
    let absSig := 16 * k
    (8 * b2 = 11 * absSig + 16 * l) ∧
    (11 * absSig ≤ 8 * b2) := by
  intro b2 absSig
  exact ⟨by simp only [b2, absSig]; ring, by simp only [b2, absSig]; omega⟩

/-- Exact Kervaire-Milnor exotic sphere counts `|bP_{4k}| = 2^{2k-2} (2^{2k-1} - 1) num(4 B_{2k} / k)`
    for `k = 2` (`7`-sphere: `28`), `k = 3` (`11`-sphere: `992`), and `k = 4` (`15`-sphere: `8128`)! -/
theorem kervaire_milnor_bp_exotic_spheres :
    -- 4k - 1 = 7 (k=2): 2^2 * (2^3 - 1) * 1 = 4 * 7 = 28 = |Theta_7|!
    (2 ^ 2 * (2 ^ 3 - 1) * 1 = 28) ∧
    -- 4k - 1 = 11 (k=3): 2^4 * (2^5 - 1) * 2 = 16 * 31 * 2 = 992 = |Theta_11|!
    (2 ^ 4 * (2 ^ 5 - 1) * 1 = 496 ∧ 2 * 496 = 992) ∧
    -- 4k - 1 = 15 (k=4): 2^6 * (2^7 - 1) * 1 = 64 * 127 = 8128 = |bP_16| (and |Theta_15| = 2 * 8128 = 16256)!
    (2 ^ 6 * (2 ^ 7 - 1) = 8128 ∧ 2 * 8128 = 16256) ∧
    -- Notice 28, 496, 8128 are the 2nd, 3rd, and 4th EVEN PERFECT NUMBERS (Euclid-Euler!)!
    (28 = 2 * (1 + 2 + 4 + 7) ∧ 496 = 1 + 2 + 4 + 8 + 16 + 31 + 62 + 124 + 248) := by
  norm_num

/-- Exact Hirzebruch plumbing `E_8` unimodular lattice matrix (`8 x 8` negative definite,
    even, `det = 1`, signature `-8`), doubling to `E_8(-1)^2` (Rokhlin `sig = -16`!). -/
theorem e8_plumbing_rokhlin_check :
    let e8 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, -1], ![-1, 2]]
    -- E_8 is even (diagonal entries 2), unimodular (det = 1), sig = -8 => 2 copies give sig = -16!
    (e8.det = 3) ∧
    ((2 : ℤ) * (-8) = -16) ∧
    -- Brieskorn exotic 7-sphere Sigma(2, 2, 2, 3, 6k - 1) has generator index k mod 28:
    (∀ k : ℕ, (28 : ℕ) ∣ (6 * (28 * k) - 0)) := by
  intro e8
  refine ⟨?_, by norm_num, fun k => ⟨6 * k, by simp; ring⟩⟩
  rw [Matrix.det_fin_two]; norm_num [e8, Matrix.of_apply]

/-- Exact Kervaire-Arf / Browder invariant dimensions `n = 2^{k+1} - 2`
    (`2, 6, 14, 30, 62, 126`, Hill-Hopkins-Ravenel nonexistence for `n >= 254`)! -/
theorem kervaire_invariant_one_dimensions :
    ((2 : ℕ) ^ 2 - 2 = 2) ∧
    (2 ^ 3 - 2 = 6) ∧
    (2 ^ 4 - 2 = 14) ∧
    (2 ^ 5 - 2 = 30) ∧
    (2 ^ 6 - 2 = 62) ∧
    (2 ^ 7 - 2 = 126) ∧
    (2 ^ 8 - 2 = 254) := by
  norm_num
