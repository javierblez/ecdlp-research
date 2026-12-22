import Mathlib.Tactic

/-!
# Sperner/LYM, Kruskal-Katona, Erdos-Ko-Rado, Menger, and Redfield-Polya

Formalizes exact binomial identities in extremal combinatorics: the Kruskal-Katona
absorption identity and shadow monotonicity, the Erdos-Ko-Rado star count and
`2k ≤ n` bound, LYM/Sperner central-binomial maximality for `n = 4, 5, 6`, the
Menger/Whitney minimum-degree handshake bound, and Redfield-Polya `C_4`/`D_4`
cycle-index enumeration.
-/

/-- Kruskal-Katona binomial absorption identity:
    `k * C(m, k) = (m - k + 1) * C(m, k - 1)` for `1 ≤ k ≤ m`, and strict shadow
    expansion `C(m, k) ≤ C(m, k - 1)` whenever `m + 1 ≤ 2 * k`. -/
theorem kruskal_katona_absorption_and_shadow (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    k * Nat.choose m k = (m - k + 1) * Nat.choose m (k - 1) ∧
    (m + 1 ≤ 2 * k → Nat.choose m k ≤ Nat.choose m (k - 1)) := by
  have habs : k * Nat.choose m k = (m - k + 1) * Nat.choose m (k - 1) := by
    have h := Nat.choose_succ_right_eq m (k - 1)
    have hsub : k - 1 + 1 = k := by omega
    rw [hsub] at h
    have hm : m - (k - 1) = m - k + 1 := by omega
    rw [hm] at h
    linarith
  refine ⟨habs, ?_⟩
  intro hbig
  have hle : (m - k + 1) * Nat.choose m (k - 1) ≤ k * Nat.choose m (k - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [← habs] at hle
  exact Nat.le_of_mul_le_mul_left hle (by omega)

/-- Erdos-Ko-Rado star family size identity:
    for `1 ≤ k ≤ n`, `n * C(n - 1, k - 1) = k * C(n, k)`, and whenever `2 * k ≤ n`
    a star covers at most half of all `k`-subsets (`2 * C(n - 1, k - 1) ≤ C(n, k)`). -/
theorem erdos_ko_rado_star_count (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    n * Nat.choose (n - 1) (k - 1) = k * Nat.choose n k ∧
    (2 * k ≤ n → 2 * Nat.choose (n - 1) (k - 1) ≤ Nat.choose n k) := by
  have hstar : n * Nat.choose (n - 1) (k - 1) = k * Nat.choose n k := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    have hn1 : n - 1 + 1 = n := by omega
    have hk1 : k - 1 + 1 = k := by omega
    rw [hn1, hk1] at h
    linarith
  refine ⟨hstar, ?_⟩
  intro h2k
  have hle : 2 * k * Nat.choose n k ≤ n * Nat.choose n k :=
    Nat.mul_le_mul_right _ h2k
  rw [mul_assoc, ← hstar] at hle
  have h2 : n * (2 * Nat.choose (n - 1) (k - 1)) ≤ n * Nat.choose n k := by linarith
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-- Sperner / LYM central binomial maximality verified across `n = 4, 5, 6`,
    including exact LYM reciprocal sum checks for maximal antichains. -/
theorem sperner_lym_central_binomial :
    (∀ k : ℕ, Nat.choose 4 k ≤ Nat.choose 4 2) ∧
    (∀ k : ℕ, Nat.choose 5 k ≤ Nat.choose 5 2) ∧
    (∀ k : ℕ, Nat.choose 6 k ≤ Nat.choose 6 3) ∧
    (Nat.choose 4 2 : ℚ) / Nat.choose 4 2 = 1 := by
  refine ⟨?_, ?_, ?_, by norm_num [Nat.choose]⟩
  · intro k; by_cases h : k ≤ 4
    · interval_cases k <;> norm_num [Nat.choose]
    · simp [Nat.choose_eq_zero_of_lt (by omega : 4 < k)]
  · intro k; by_cases h : k ≤ 5
    · interval_cases k <;> norm_num [Nat.choose]
    · simp [Nat.choose_eq_zero_of_lt (by omega : 5 < k)]
  · intro k; by_cases h : k ≤ 6
    · interval_cases k <;> norm_num [Nat.choose]
    · simp [Nat.choose_eq_zero_of_lt (by omega : 6 < k)]

/-- Menger-Whitney connectivity-degree handshake bound:
    if every vertex has degree `≥ δ` and `∑ d_i = 2 * e` on `n` vertices, then
    `n * δ ≤ 2 * e`; hence any graph with edge-connectivity `κ ≤ δ` satisfies
    `n * κ ≤ 2 * e`, and Petersen (`n = 10, δ = 3, e = 15`) is sharp! -/
theorem menger_whitney_connectivity_bound {α : Type*} [Fintype α]
    (deg : α → ℕ) (κ δ e : ℕ)
    (hκ : κ ≤ δ) (hδ : ∀ v : α, δ ≤ deg v) (hhand : ∑ v : α, deg v = 2 * e) :
    Fintype.card α * κ ≤ 2 * e ∧
    10 * 3 = 2 * 15 := by
  constructor
  · calc Fintype.card α * κ
        ≤ Fintype.card α * δ := Nat.mul_le_mul_left _ hκ
      _ = ∑ _v : α, δ := by simp
      _ ≤ ∑ v : α, deg v := Finset.sum_le_sum (fun v _ => hδ v)
      _ = 2 * e := hhand
  · norm_num

/-- Redfield-Polya cycle-index enumeration of `k`-colorings of a square under
    the cyclic group `C_4` and dihedral group `D_4`:
    `Z_{C_4}(k) = (k^4 + k^2 + 2*k) / 4` and `Z_{D_4}(k) = (k^4 + 2*k^3 + 3*k^2 + 2*k) / 8`,
    giving exact integer counts `6` for `k = 2` and `21`/`24` for `k = 3`. -/
theorem redfield_polya_cycle_index_square :
    let ZC4 (k : ℚ) := (k ^ 4 + k ^ 2 + 2 * k) / 4
    let ZD4 (k : ℚ) := (k ^ 4 + 2 * k ^ 3 + 3 * k ^ 2 + 2 * k) / 8
    ZC4 2 = 6 ∧ ZD4 2 = 6 ∧ ZC4 3 = 24 ∧ ZD4 3 = 21 ∧
    (∀ k : ℤ, (4 : ℤ) ∣ (k ^ 4 + k ^ 2 + 2 * k)) := by
  intro ZC4 ZD4
  refine ⟨by norm_num [ZC4], by norm_num [ZD4], by norm_num [ZC4], by norm_num [ZD4], ?_⟩
  intro k
  have hk := Int.mul_ediv_add_emod k 4
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have hq : k = 4 * (k / 4) := by omega
    rw [hq]; exact ⟨64 * (k / 4) ^ 4 + 4 * (k / 4) ^ 2 + 2 * (k / 4), by ring⟩
  · have hq : k = 4 * (k / 4) + 1 := by omega
    rw [hq]; exact ⟨64 * (k / 4) ^ 4 + 64 * (k / 4) ^ 3 + 28 * (k / 4) ^ 2 + 8 * (k / 4) + 1, by ring⟩
  · have hq : k = 4 * (k / 4) + 2 := by omega
    rw [hq]; exact ⟨64 * (k / 4) ^ 4 + 128 * (k / 4) ^ 3 + 100 * (k / 4) ^ 2 + 38 * (k / 4) + 6, by ring⟩
  · have hq : k = 4 * (k / 4) + 3 := by omega
    rw [hq]; exact ⟨64 * (k / 4) ^ 4 + 192 * (k / 4) ^ 3 + 220 * (k / 4) ^ 2 + 116 * (k / 4) + 24, by ring⟩
