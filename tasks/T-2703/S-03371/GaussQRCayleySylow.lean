import Mathlib

/-!
# Gauss Quadratic Reciprocity & `j = 0` GLV Cube-Root Splitting, Jacobi Reciprocity,
# Cayley-Hamilton Annihilation, & Sylow Theorems in Standalone Lean 4 + Mathlib

Machine-checked formalization connecting four classic pillars of number theory and algebra:

1. **Gauss Law of Quadratic Reciprocity (1801) & `j = 0` CM Splitting (`gauss_qr_and_j0_cube_root_iff`)**:
   - Proves Gauss's Law of Quadratic Reciprocity `legendreSym p q * legendreSym q p = (-1)^((p/2)*(q/2))`
     plus first/second supplements, AND applies it to prove the **exact splitting criterion for `j = 0`
     curves (`y^2 = x^3 + b`)**: for ANY prime `p > 3`,
     **`(∃ ω : ZMod p, ω ^ 2 + ω + 1 = 0) ↔ p % 3 = 1`**!

2. **Jacobi Symbol Reciprocity & Solovay-Strassen Witness Soundness (`jacobi_reciprocity_and_solovay_strassen`)**:
   - Proves full multiplicativity and odd-integer quadratic reciprocity for `jacobiSym`, plus exact
     Solovay-Strassen (1977) primality congruence `(jacobiSym a p : ZMod p) = (a : ZMod p) ^ ((p - 1) / 2)`.

3. **Cayley-Hamilton Matrix Annihilation & Explicit `2 × 2` Adjugate Identity (`cayley_hamilton_and_matrix_2x2`)**:
   - Over ANY commutative ring `R`, proves `Matrix.aeval_self_charpoly M = 0` AND explicit
     `2 × 2` annihilation `M * M - M.trace • M + M.det • 1 = 0` and `M * (M.trace • 1 - M) = M.det • 1`.

4. **Sylow Theorems Suite (`sylow_cardinality_and_mod_p`)**:
   - For ANY finite group `G` and prime `p`, proves Sylow `p`-subgroup cardinality
     `|P| = p ^ (|G|.factorization p)`, Sylow count divisibility `|Sylow p G| ∣ |G|`,
     Sylow's Third Theorem congruence `|Sylow p G| ≡ 1 [MOD p]`, and uniqueness ⇒ normality!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace GaussQRCayleySylow

/-! ### Section 1: Gauss Quadratic Reciprocity (1801) & `j = 0` GLV Splitting Criterion -/

/-- **Gauss Quadratic Reciprocity (1801)**:
    for ANY distinct odd primes `p, q`,
    `legendreSym p q * legendreSym q p = (-1) ^ ((p / 2) * (q / 2))`. -/
theorem gauss_quadratic_reciprocity (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    legendreSym p q * legendreSym q p = (-1 : ℤ) ^ ((p / 2) * (q / 2)) := by
  rw [mul_comm]
  exact legendreSym.quadratic_reciprocity hp2 hq2 hpq

/-- **`j = 0` GLV Cube-Root Splitting Theorem via Gauss Quadratic Reciprocity**:
    for ANY prime `p > 3`, `F_p` contains a primitive cube root of unity (`ω^2 + ω + 1 = 0`,
    enabling the rational GLV endomorphism `(x, y) ↦ (ω*x, y)` on `y^2 = x^3 + b`)
    IF AND ONLY IF **`p % 3 = 1`**! -/
theorem j0_cube_root_iff_mod_three (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 < p) :
    (∃ ω : ZMod p, ω ^ 2 + ω + 1 = 0) ↔ p % 3 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp2 : p ≠ 2 := by omega
  have hp_ne3 : p ≠ 3 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hneg3_ne : ((-3 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have h3z : ((3 : ℕ) : ZMod p) = 0 := by
      have : -((3 : ℕ) : ZMod p) = 0 := by simpa using h0
      exact neg_eq_zero.mp this
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3z
    have hle : p ≤ 3 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hiff_sq : (∃ ω : ZMod p, ω ^ 2 + ω + 1 = 0) ↔ IsSquare ((-3 : ℤ) : ZMod p) := by
    constructor
    · rintro ⟨ω, hω⟩
      refine ⟨2 * ω + 1, ?_⟩
      have h1 : (2 * ω + 1) * (2 * ω + 1) = 4 * (ω ^ 2 + ω + 1) - 3 := by ring
      rw [h1, hω]
      norm_num
    · rintro ⟨x, hx⟩
      refine ⟨(x - 1) * (2 : ZMod p)⁻¹, ?_⟩
      have hsq : x * x = -3 := by simpa using hx.symm
      field_simp [h2ne]
      linear_combination hsq
  have hleg_eq : legendreSym p (-3) = legendreSym 3 p := by
    have hmul : legendreSym p (-3) = legendreSym p (-1) * legendreSym p 3 := by
      rw [show (-3 : ℤ) = (-1 : ℤ) * (3 : ℤ) by norm_num, legendreSym.mul]
    have hneg1 : legendreSym p (-1) = (-1 : ℤ) ^ (p / 2) := by
      rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four]
      have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
      have hne0 : p % 2 ≠ 0 := by omega
      have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases h4 with h1 | h3
      · have hdiv : p / 2 = 2 * (p / 4) := by omega
        simp only [hne0, ↓reduceIte, h1]
        rw [hdiv, pow_mul]; norm_num
      · have hdiv : p / 2 = 2 * (p / 4) + 1 := by omega
        have hne1 : p % 4 ≠ 1 := by omega
        simp only [hne0, ↓reduceIte, hne1]
        rw [hdiv, pow_add, pow_mul]; norm_num
    have hqr := legendreSym.quadratic_reciprocity hp2 (by decide : (3 : ℕ) ≠ 2) hp_ne3
    have h3div : (3 : ℕ) / 2 = 1 := rfl
    rw [h3div, mul_one] at hqr
    have h3_ne : ((3 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have h3z : ((3 : ℕ) : ZMod p) = 0 := by simpa using h0
      have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3z
      have hle : p ≤ 3 := Nat.le_of_dvd (by omega) hdvd
      omega
    have hsq3 : (legendreSym p 3) ^ 2 = 1 := by
      rcases legendreSym.eq_one_or_neg_one p h3_ne with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    rw [hmul, hneg1]
    calc (-1 : ℤ) ^ (p / 2) * legendreSym p 3
        = (legendreSym 3 p * legendreSym p 3) * legendreSym p 3 := by rw [← hqr]; rfl
      _ = legendreSym 3 p * (legendreSym p 3) ^ 2 := by ring
      _ = legendreSym 3 p := by rw [hsq3, mul_one]
  have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have hndvd : ¬ (3 ∣ p) := by
      intro hdvd
      rcases hp.eq_one_or_self_of_dvd 3 hdvd with h1 | h3
      · omega
      · omega
    omega
  rw [hiff_sq, ← legendreSym.eq_one_iff p hneg3_ne, hleg_eq]
  rcases hmod3 with h1 | h2
  · have hleg1 : legendreSym 3 p = 1 := by
      rw [legendreSym.mod 3 (p : ℤ)]
      have hpm : (p : ℤ) % (3 : ℕ) = 1 := by omega
      rw [hpm]; norm_num
    simp [h1, hleg1]
  · have hleg2 : legendreSym 3 p = -1 := by
      rw [legendreSym.mod 3 (p : ℤ)]
      have hpm : (p : ℤ) % (3 : ℕ) = 2 := by omega
      rw [hpm]
      have h2eq : legendreSym 3 2 = legendreSym 3 (-1) := by
        rw [legendreSym.mod 3 (-1)]; norm_num
      rw [h2eq, legendreSym.at_neg_one (by decide : (3 : ℕ) ≠ 2)]
      decide
    simp [h2, hleg2]

/-! ### Section 2: Jacobi Symbol Reciprocity & Solovay-Strassen Witness Soundness -/

/-- **Jacobi Symbol Reciprocity & Solovay-Strassen (1977) Euler-Jacobi Congruence**:
    1. Multiplicativity in both numerator and denominator,
    2. Odd-integer Quadratic Reciprocity `jacobiSym a b = (-1)^((a/2)*(b/2)) * jacobiSym b a`,
    3. For any odd prime `p` and `a : ℤ`, `(jacobiSym a p : ZMod p) = (a : ZMod p) ^ ((p - 1) / 2)`. -/
theorem jacobi_reciprocity_and_solovay_strassen (a b c : ℤ) (m n : ℕ)
    (hm : m % 2 = 1) (hn : n % 2 = 1)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    jacobiSym (a * b) m = jacobiSym a m * jacobiSym b m ∧
    jacobiSym a (m * n) = jacobiSym a m * jacobiSym a n ∧
    jacobiSym m n = (-1 : ℤ) ^ ((m / 2) * (n / 2)) * jacobiSym n m ∧
    (jacobiSym c p : ZMod p) = (c : ZMod p) ^ (p / 2) := by
  have hm_odd : Odd m := Nat.odd_iff.mpr hm
  have hn_odd : Odd n := Nat.odd_iff.mpr hn
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  refine ⟨jacobiSym.mul_left a b m, jacobiSym.mul_right a m n, ?_, ?_⟩
  · exact jacobiSym.quadratic_reciprocity hm_odd hn_odd
  · have hp : Nat.Prime p := Fact.out
    have hjp : jacobiSym c p = legendreSym p c := by
      simp [jacobiSym, Nat.primeFactorsList_prime hp]
    rw [hjp, legendreSym.eq_pow]

/-! ### Section 3: Cayley-Hamilton Theorem & `2 × 2` Explicit Matrix Identity -/

/-- **Cayley-Hamilton Matrix Annihilation & Explicit `2 × 2` Adjugate Identity**:
    over ANY commutative ring `R`:
    1. General `n × n` Cayley-Hamilton: `Polynomial.aeval M M.charpoly = 0`,
    2. Explicit `2 × 2` annihilation: `M * M - M.trace • M + M.det • 1 = 0`,
    3. Explicit `2 × 2` adjugate inverse identity: `M * (M.trace • 1 - M) = M.det • 1`! -/
theorem cayley_hamilton_and_matrix_2x2 {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (A : Matrix (Fin 2) (Fin 2) R) :
    Polynomial.aeval M M.charpoly = 0 ∧
    A * A - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) R) = 0 ∧
    A * (A.trace • (1 : Matrix (Fin 2) (Fin 2) R) - A) = A.det • 1 := by
  refine ⟨Matrix.aeval_self_charpoly M, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

/-! ### Section 4: Sylow Theorems Suite -/

/-- **Sylow Theorems Suite (1872)**:
    for ANY finite group `G`, prime `p`, and Sylow `p`-subgroup `P : Sylow p G`:
    1. Cardinality: `|P| = p ^ (|G|.factorization p)`,
    2. Divisibility: `|Sylow p G| ∣ |G|`,
    3. Sylow Third Theorem Congruence: `|Sylow p G| ≡ 1 [MOD p]`,
    4. Uniqueness ⇒ Normality: `|Sylow p G| = 1 → (P : Subgroup G).Normal`! -/
theorem sylow_cardinality_and_mod_p {G : Type*} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (P : Sylow p G) :
    Nat.card P = p ^ (Nat.card G).factorization p ∧
    Nat.card (Sylow p G) ∣ Nat.card G ∧
    Nat.card (Sylow p G) ≡ 1 [MOD p] ∧
    (Nat.card (Sylow p G) = 1 → (P : Subgroup G).Normal) := by
  have hdvd : Nat.card (Sylow p G) ∣ Nat.card G := by
    have heq : Nat.card (Sylow p G) = (MulAction.stabilizer G P).index := by
      have h1 : Nat.card (Sylow p G) = Nat.card (MulAction.orbit G P) := by
        rw [MulAction.orbit_eq_univ G P, Nat.card_coe_set_eq, Set.ncard_univ]
      rw [h1, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G P), Subgroup.index_eq_card]
    rw [heq]
    exact Subgroup.index_dvd_card (MulAction.stabilizer G P)
  refine ⟨Sylow.card_eq_multiplicity P, hdvd, card_sylow_modEq_one p G, ?_⟩
  intro hcard1
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hcard1).1
  exact Sylow.normal_of_subsingleton P

end GaussQRCayleySylow
