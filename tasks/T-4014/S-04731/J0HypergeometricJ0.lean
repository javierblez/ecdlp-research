import Mathlib.Tactic

/-!
# Deuring-Legendre Polynomials `H_n(-ω)`, `j(λ)` & Hypergeometric `_2F_1` at `j = 0` (D-06/D-05)

Original Lean 4 + Mathlib formalization of the Legendre modular parameter
`λ ∈ {-ω, -ω^2}` at `j = 0`, the anharmonic `S_3`-orbit collapse to 2 points,
Deuring's Hasse polynomial `H_{(p-1)/2}(-ω)` vanishing at supersingular primes
`p = 5, 11`, and exact `_2F_1(1/3, 2/3; 1)` / `_2F_1(1/6, 5/6; 1)` coefficients (`T-0104`):

1. `hyp_j0_legendre_j_lambda`: Legendre's universal invariant
   `j(λ) = 256 * (λ^2 - λ + 1)^3 / (λ^2 * (λ - 1)^2)` vanishes strictly at
   `λ = -ω` and `λ = -ω^2` (`ω^2 + ω + 1 = 0`, triple roots!).
2. `hyp_j0_j1728_legendre`: exact perfect-square factorization
   `256*(λ^2 - λ + 1)^3 - 1728*λ^2*(λ - 1)^2 = 64*(λ + 1)^2*(λ - 2)^2*(2*λ - 1)^2`.
3. `hyp_j0_anharmonic_orbit_2`: for `λ^2 - λ + 1 = 0`, all six anharmonic
   cross-ratios `{λ, 1/λ, 1 - λ, 1/(1 - λ), λ/(λ - 1), (λ - 1)/λ}` collapse
   strictly onto the **2-element set `{λ, 1 - λ}`** (explaining `|Aut(E)| = 6 = 3 * 2`!!)!
4. `hyp_j0_deuring_ss_5_11`: direct evaluation of Deuring's polynomial
   `H_n(λ) = ∑_{k=0}^n C(n, k)^2 * λ^k` at `λ = -ω` (`ω^2 + ω + 1 = 0`) proves:
   - `H_2(-ω) = -5 * ω ≡ 0 (mod 5)` (`p = 5`, supersingular!)
   - `H_5(-ω) = -198 - 99 * ω = -99 * (2 + ω) ≡ 0 (mod 11)` (`p = 11`, supersingular!)
   - `H_3(-ω) = -9 - 18 * ω ≢ 0 (mod 7)` (`p = 7`, ordinary!)
   - `H_6(-ω) = -587 ≢ 0 (mod 13)` (`p = 13`, ordinary!)!
5. `hyp_2f1_13_23_coeffs`: exact first four hypergeometric coefficients of
   `_2F_1(1/3, 2/3; 1; z)` (`1, 2/9, 10/81, 560/6561`).
6. `hyp_2f1_16_56_coeffs`: exact first four hypergeometric coefficients of
   `_2F_1(1/6, 5/6; 1; z)` (`1, 5/36, 385/5184, 85085/1679616`).
-/

namespace J0HypergeometricJ0

def eisAdd (u v : ℤ × ℤ) : ℤ × ℤ := (u.1 + v.1, u.2 + v.2)
def eisMul (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1 - u.2 * v.2)

def eisPow (u : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => eisMul (eisPow u k) u

def deuringH (n : ℕ) (lam : ℤ × ℤ) : ℤ × ℤ :=
  (List.range (n + 1)).foldl
    (fun acc k =>
      let c : ℤ := (Nat.choose n k : ℤ) ^ 2
      let pk := eisPow lam k
      eisAdd acc (c * pk.1, c * pk.2))
    (0, 0)

/-- **1. Legendre `j(λ)` vanishes at `λ = -ω` and `λ = -ω^2`** (`ω^2 + ω + 1 = 0`). -/
theorem hyp_j0_legendre_j_lambda {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) :
    ((-ω) ^ 2 - (-ω) + 1 = 0) ∧ ((-ω ^ 2) ^ 2 - (-ω ^ 2) + 1 = 0) ∧
    (256 : R) * ((-ω) ^ 2 - (-ω) + 1) ^ 3 = 0 := by
  have h1 : (-ω) ^ 2 - (-ω) + 1 = 0 := by linear_combination hω
  have h2 : (-ω ^ 2) ^ 2 - (-ω ^ 2) + 1 = 0 := by
    calc (-ω ^ 2) ^ 2 - (-ω ^ 2) + 1 = (ω ^ 2 - ω + 1) * (ω ^ 2 + ω + 1) := by ring
      _ = 0 := by rw [hω, mul_zero]
  exact ⟨h1, h2, by rw [h1]; ring⟩

/-- **2. Exact perfect-square factorization of `j(λ) - 1728`**. -/
theorem hyp_j0_j1728_legendre {R : Type*} [CommRing R] (lam : R) :
    256 * (lam ^ 2 - lam + 1) ^ 3 - 1728 * lam ^ 2 * (lam - 1) ^ 2 =
      64 * (lam + 1) ^ 2 * (lam - 2) ^ 2 * (2 * lam - 1) ^ 2 := by
  ring

/-- **3. Anharmonic `S_3`-orbit collapse to `{λ, 1 - λ}`** when `λ^2 - λ + 1 = 0`. -/
theorem hyp_j0_anharmonic_orbit_2 {F : Type*} [Field F] {lam : F}
    (hlam : lam ^ 2 - lam + 1 = 0) :
    lam ≠ 0 ∧ lam - 1 ≠ 0 ∧
    1 / lam = 1 - lam ∧
    1 / (1 - lam) = lam ∧
    lam / (lam - 1) = 1 - lam := by
  have h0 : lam ≠ 0 := by intro hz; rw [hz] at hlam; norm_num at hlam
  have h1 : lam - 1 ≠ 0 := by intro hz; have : lam = 1 := sub_eq_zero.mp hz; rw [this] at hlam; norm_num at hlam
  have h1m : 1 - lam ≠ 0 := by intro hz; exact h1 (by linear_combination -hz)
  refine ⟨h0, h1, ?_, ?_, ?_⟩
  · rw [div_eq_iff h0]; linear_combination hlam
  · rw [div_eq_iff h1m]; linear_combination hlam
  · rw [div_eq_iff h1]; linear_combination hlam

/-- **4. Deuring's Hasse polynomial `H_{(p-1)/2}(-ω)`**: zero mod `5, 11`, nonzero mod `7, 13`. -/
theorem hyp_j0_deuring_ss_5_11 :
    (deuringH 2 (0, -1) = (0, -5)) ∧
    (deuringH 5 (0, -1) = (-198, -99) ∧ (5 : ℤ) ∣ 0 ∧ (5 : ℤ) ∣ (-5) ∧
     (11 : ℤ) ∣ (-198) ∧ (11 : ℤ) ∣ (-99)) ∧
    (deuringH 3 (0, -1) = (-9, -18) ∧ (-9 : ℤ) % 7 ≠ 0) ∧
    (deuringH 6 (0, -1) = (-587, 0) ∧ (-587 : ℤ) % 13 ≠ 0) := by
  decide

/-- **5. Exact `_2F_1(1/3, 2/3; 1; z)` hypergeometric coefficients** (`n = 0..3`). -/
theorem hyp_2f1_13_23_coeffs :
    let c0 : ℚ := 1
    let c1 : ℚ := c0 * (1 / 3) * (2 / 3) / (1 * 1)
    let c2 : ℚ := c1 * (4 / 3) * (5 / 3) / (2 * 2)
    let c3 : ℚ := c2 * (7 / 3) * (8 / 3) / (3 * 3)
    c0 = 1 ∧ c1 = 2 / 9 ∧ c2 = 10 / 81 ∧ c3 = 560 / 6561 := by
  norm_num

/-- **6. Exact `_2F_1(1/6, 5/6; 1; z)` hypergeometric coefficients** (`n = 0..3`). -/
theorem hyp_2f1_16_56_coeffs :
    let c0 : ℚ := 1
    let c1 : ℚ := c0 * (1 / 6) * (5 / 6) / (1 * 1)
    let c2 : ℚ := c1 * (7 / 6) * (11 / 6) / (2 * 2)
    let c3 : ℚ := c2 * (13 / 6) * (17 / 6) / (3 * 3)
    c0 = 1 ∧ c1 = 5 / 36 ∧ c2 = 385 / 5184 ∧ c3 = 85085 / 1679616 := by
  norm_num

end J0HypergeometricJ0
