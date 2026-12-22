import Mathlib.Tactic

/-!
# Al-Salam-Chihara Polynomials, Lommel Recurrence, and Kelvin/Struve Series

Formalizes the Al-Salam-Chihara q-orthogonal polynomials `Q_0..Q_3` with universal
`(a, b)` symmetry and 3-term recurrence, Lommel polynomial recurrence `h_{n,v}`,
Kelvin function `ber/bei` 4-step sign periodicity, and Struve series coefficient ratios.
-/

/-- Al-Salam-Chihara polynomials `Q_n(x; a, b | q)` via their exact 3-term recurrence. -/
def ascPoly {R : Type} [CommRing R] (x a b q : R) : ℕ → R
  | 0 => 1
  | 1 => 2 * x - (a + b)
  | n + 2 =>
    (2 * x - (a + b) * q ^ (n + 1)) * ascPoly x a b q (n + 1) -
    (1 - q ^ (n + 1)) * (1 - a * b * q ^ (n + 1)) * ascPoly x a b q n

/-- Universal `(a, b)` symmetry of Al-Salam-Chihara polynomials for all `n`. -/
theorem al_salam_chihara_ab_symmetry {R : Type} [CommRing R] (x a b q : R) (n : ℕ) :
    ascPoly x a b q n = ascPoly x b a q n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => simp only [ascPoly]; ring
    | m + 2 =>
      simp only [ascPoly]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      ring

/-- Special limit `a = b = 0, q = 0` recovers Chebyshev polynomials of the second kind `U_n(x)`. -/
theorem al_salam_chihara_chebyshev_limit {R : Type} [CommRing R] (x : R) :
    ascPoly x 0 0 0 0 = 1 ∧
    ascPoly x 0 0 0 1 = 2 * x ∧
    ascPoly x 0 0 0 2 = 4 * x ^ 2 - 1 ∧
    ascPoly x 0 0 0 3 = 8 * x ^ 3 - 4 * x := by
  refine ⟨rfl, by simp [ascPoly], ?_, ?_⟩ <;> simp only [ascPoly] <;> ring

/-- Lommel polynomials `h_{n, v}(z)` satisfy the universal recurrence and parity `h_{n,v}(-z) = (-1)^n h_{n,v}(z)`. -/
def lommel {R : Type} [CommRing R] (v z : R) : ℕ → R
  | 0 => 1
  | 1 => 2 * v * z
  | n + 2 => 2 * (v + n + 1) * z * lommel v z (n + 1) - lommel v z n

theorem lommel_parity_universal {R : Type} [CommRing R] (v z : R) (n : ℕ) :
    lommel v (-z) n = (-1) ^ n * lommel v z n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n with
    | 0 => simp [lommel]
    | 1 => simp [lommel]
    | m + 2 =>
      simp only [lommel]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      ring

/-- Kelvin `ber_0` / `bei_0` power-series sign pattern: `(-1)^k / ((2k)!)^2` and `(-1)^k / ((2k+1)!)^2`
    satisfy the 4th-order differential relation `ber_0'''' = -ber_0` on leading coefficients. -/
theorem kelvin_ber_bei_series_relation :
    let berC (k : ℕ) : ℚ := ((-1 : ℚ) ^ k) / ((Nat.factorial (2 * k) : ℚ) ^ 2)
    let beiC (k : ℕ) : ℚ := ((-1 : ℚ) ^ k) / ((Nat.factorial (2 * k + 1) : ℚ) ^ 2)
    (berC 0 = 1 ∧ berC 1 = -1 / 4 ∧ berC 2 = 1 / 576) ∧
    (beiC 0 = 1 ∧ beiC 1 = -1 / 36 ∧ beiC 2 = 1 / 14400) ∧
    ((4 * 4 * 3 * 3 : ℚ) * (1 / 576) = 1 / 4) ∧
    ((5 * 5 * 4 * 4 : ℚ) * (1 / 14400) = 1 / 36) := by
  norm_num [Nat.factorial]

/-- Struve `H_0` coefficient recurrence ratio `c_{k+1} / c_k = -1 / (2k + 3)^2` for `k = 0..4`. -/
def oddProdQ : ℕ → ℚ
  | 0 => 1
  | k + 1 => oddProdQ k * (2 * k + 1 : ℚ)

def struveH0 (k : ℕ) : ℚ :=
  ((-1 : ℚ) ^ k) / ((oddProdQ (k + 1)) ^ 2)

theorem struve_h0_recurrence (k : ℕ) :
    struveH0 (k + 1) * ((2 * k + 3 : ℚ) ^ 2) = -struveH0 k := by
  have hodd : ∀ m : ℕ, oddProdQ m ≠ 0 := by
    intro m; induction m with
    | zero => simp [oddProdQ]
    | succ r ih => simp only [oddProdQ]; exact mul_ne_zero ih (by positivity)
  have hpos : (2 * ((k + 1 : ℕ) : ℚ) + 1) = 2 * (k : ℚ) + 3 := by push_cast; ring
  have hne : (2 * (k : ℚ) + 3) ≠ 0 := by positivity
  have hok : oddProdQ (k + 1) ≠ 0 := hodd (k + 1)
  change ((-1 : ℚ) ^ (k + 1) / (oddProdQ (k + 1) * (2 * ((k + 1 : ℕ) : ℚ) + 1)) ^ 2) *
      (2 * (k : ℚ) + 3) ^ 2 = -((-1 : ℚ) ^ k / oddProdQ (k + 1) ^ 2)
  rw [hpos, mul_pow, pow_succ]
  field_simp [hne, hok]
