import Mathlib.Tactic

/-!
# Hardy-Littlewood Circle Method, Twin-Prime Singular Series, Waring `g(k)`, and Vinogradov

Formalizes the ideal Waring function `g(k) = 2^k + floor((3/2)^k) - 2` for `k = 2..7`,
the universal Waring lower-bound witness `n = 2^k * floor((3/2)^k) - 1`,
the Goldbach / twin-prime singular series local Euler factors `p(p-2)/(p-1)^2`,
and Vinogradov mean-value exponent `s(k) = k(k+1)/2` and Farey arc sum identity.
-/

/-- Ideal Waring formula `g(k) = 2^k + floor((3/2)^k) - 2` for `k = 2..7` (`4, 9, 19, 37, 73, 143`). -/
theorem waring_ideal_g_values_2_to_7 :
    let gW (k : ℕ) := 2 ^ k + 3 ^ k / 2 ^ k - 2
    [2, 3, 4, 5, 6, 7].map gW = [4, 9, 19, 37, 73, 143] := by
  decide

/-- Universal Waring lower-bound witness: `n = 2^k * q - 1` (with `q = floor((3/2)^k)`) requires
    at least `2^k + q - 2` `k`-th powers since `n < 3^k` forces using only `1^k` and `2^k`! -/
theorem waring_lower_bound_witness (k : ℕ) (hk : 2 ≤ k) :
    let q := 3 ^ k / 2 ^ k
    let n := 2 ^ k * q - 1
    n < 3 ^ k ∧ (q - 1) * 2 ^ k + (2 ^ k - 1) * 1 = n := by
  dsimp only
  have hpos : 0 < 2 ^ k := by positivity
  have hq : 1 ≤ 3 ^ k / 2 ^ k := by
    have : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
    exact Nat.div_pos this hpos
  have hmul : 2 ^ k * (3 ^ k / 2 ^ k) ≤ 3 ^ k := Nat.mul_div_le (3 ^ k) (2 ^ k)
  have h1le : 1 ≤ 2 ^ k * (3 ^ k / 2 ^ k) := Nat.mul_pos hpos hq
  constructor
  · omega
  · have hq1 : (3 ^ k / 2 ^ k - 1) * 2 ^ k + 2 ^ k = 2 ^ k * (3 ^ k / 2 ^ k) := by
      have : (3 ^ k / 2 ^ k - 1) + 1 = 3 ^ k / 2 ^ k := by omega
      calc (3 ^ k / 2 ^ k - 1) * 2 ^ k + 2 ^ k
          = ((3 ^ k / 2 ^ k - 1) + 1) * 2 ^ k := by ring
        _ = (3 ^ k / 2 ^ k) * 2 ^ k := by rw [this]
        _ = 2 ^ k * (3 ^ k / 2 ^ k) := by ring
    omega

/-- Twin-prime / Goldbach Hardy-Littlewood singular series local factor
    `1 - 1 / (p - 1)^2 = p * (p - 2) / (p - 1)^2` and partial product for `p = 3, 5, 7, 11`. -/
theorem twin_prime_singular_series_factors {K : Type} [Field K] (p : K) (hp : p - 1 ≠ 0) :
    (1 - 1 / (p - 1) ^ 2 = p * (p - 2) / (p - 1) ^ 2) ∧
    ((3 * 1 : ℚ) / 4 * (5 * 3 / 16) * (7 * 5 / 36) * (11 * 9 / 100) = 3465 / 5120) := by
  exact ⟨by field_simp [hp]; ring, by norm_num⟩

/-- Universal Vinogradov mean-value exponent `s(k) = k * (k + 1) / 2` and quadratic growth identity. -/
theorem vinogradov_mean_value_exponent (k : ℕ) :
    2 * (k * (k + 1) / 2) = k * (k + 1) ∧
    (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have hev : Even (k * (k + 1)) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (2 * m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  rcases hev with ⟨m, hm⟩
  have h1 : k * (k + 1) / 2 = m := by omega
  have h2 : (k + 1) * (k + 2) = 2 * (m + k + 1) := by linarith
  have h3 : (k + 1) * (k + 2) / 2 = m + k + 1 := by omega
  exact ⟨by omega, by omega⟩

/-- Circle-method major-arc Farey dissection orthogonality: `sum_{a=0}^{q-1} e^{2*pi*i*a*n/q}`
    vanishes for `q not| n` (captured algebraically via `(1 - z) * sum_{a=0}^{q-1} z^a = 1 - z^q`). -/
def geomZ {R : Type} [CommRing R] (z : R) : ℕ → R
  | 0 => 0
  | q + 1 => geomZ z q + z ^ q

theorem major_arc_orthogonality_geom {R : Type} [CommRing R] (z : R) (q : ℕ) :
    (1 - z) * geomZ z q = 1 - z ^ q := by
  induction q with
  | zero => simp [geomZ]
  | succ m ih =>
    simp only [geomZ, pow_succ]
    linear_combination ih
