import Mathlib

/-!
# T-8015: Exact `E_b(𝔽_p)[4]` Classification for `j = 0` Curves Across `p ≡ 1, 7 (mod 12)`

Formalizes the 4-division polynomial `P₄(b, x) = x^6 + 20*b*x^3 - 8*b^2` for
`j = 0` elliptic curves `E_b : y^2 = x^3 + b`:
1. `j0_P4_completed_square`: `P₄(b, x) = (x^3 + 10*b)^2 - 3*(6*b)^2`.
2. `j0_P4_double_y_zero_iff`: For `(x, y)` on `y^2 = x^3 + b` with `2*y ≠ 0`,
   the doubling `y`-coordinate `y([2]P) = 0 ↔ P₄(b, x) = 0`.
3. `j0_P4_cm_invariance`: If `ω^3 = 1`, then `P₄(b, ω*x) = P₄(b, x)` (CM orbit closure).
4. `j0_P4_cube_root_factorization`: If `s^2 = 3`, then
   `P₄(b, x) = (x^3 + b*(1 - s)^3) * (x^3 + b*(1 + s)^3)`.
5. `j0_P4_root_implies_three_isSquare`: If `6*b ≠ 0` and `P₄(b, x) = 0`,
   then `IsSquare (3 : F)`.
6. `j0_P4_no_roots_mod_12_eq_7`: For any prime `p` with `p % 12 = 7` and any
   `b ≠ 0` in `ZMod p`, `P₄(b, x) ≠ 0` for all `x : ZMod p` (via quadratic
   reciprocity for `3`).
7. `secp256k1_bls12_381_p_mod_12`: Certifies `p % 12 = 7` for both secp256k1
   and BLS12-381.
-/

namespace J0FourTorsion

/-- The 4-division polynomial `P₄(b, x) = x^6 + 20*b*x^3 - 8*b^2` on `E_b: y^2 = x^3 + b`. -/
def P4 {R : Type*} [CommRing R] (b x : R) : R :=
  x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2

/-- Completed-square identity: `P₄(b, x) = (x^3 + 10*b)^2 - 3*(6*b)^2`. -/
theorem j0_P4_completed_square {R : Type*} [CommRing R] (b x : R) :
    P4 b x = (x ^ 3 + 10 * b) ^ 2 - 3 * (6 * b) ^ 2 := by
  dsimp only [P4]
  ring

/-- Affine doubling criterion: for `(x, y)` on `y^2 = x^3 + b` with `2*y ≠ 0`,
`y([2]P) = 0` (i.e. `[2]P` has order 2, so `P` has exact order 4) iff `P₄(b, x) = 0`. -/
theorem j0_P4_double_y_zero_iff {F : Type*} [Field F] (b x y : F)
    (h2 : (2 : F) ≠ 0) (hy : y ≠ 0) (hcurve : y ^ 2 = x ^ 3 + b) :
    let lam := (3 * x ^ 2) / (2 * y)
    let x2 := lam ^ 2 - 2 * x
    let y2 := lam * (x - x2) - y
    y2 = 0 ↔ P4 b x = 0 := by
  dsimp only [P4]
  have h8 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 h2
  have hden : 8 * y ^ 3 ≠ 0 := mul_ne_zero h8 (pow_ne_zero 3 hy)
  have hrat : 3 * x ^ 2 / (2 * y) * (x - ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x)) - y =
      (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y ^ 3) := by
    have h4 : y ^ 4 = (x ^ 3 + b) ^ 2 := by
      calc y ^ 4 = (y ^ 2) ^ 2 := by ring
        _ = (x ^ 3 + b) ^ 2 := by rw [hcurve]
    field_simp [h2, hy, h8, hden]
    linear_combination 288 * x ^ 3 * hcurve - 64 * h4
  rw [hrat, div_eq_zero_iff]
  simp [hden]

/-- CM-orbit invariance: if `ω^3 = 1`, then `P₄(b, ω*x) = P₄(b, x)`. -/
theorem j0_P4_cm_invariance {R : Type*} [CommRing R] (b ω x : R) (hω : ω ^ 3 = 1) :
    P4 b (ω * x) = P4 b x := by
  dsimp only [P4]
  have hω6 : ω ^ 6 = 1 := by
    calc ω ^ 6 = (ω ^ 3) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hω]
      _ = 1 := one_pow 2
  rw [mul_pow, mul_pow, hω6, hω, one_mul, one_mul]

/-- Exact cube-root factorization when `s^2 = 3`:
`P₄(b, x) = (x^3 + b*(1 - s)^3) * (x^3 + b*(1 + s)^3)`. -/
theorem j0_P4_cube_root_factorization {R : Type*} [CommRing R] (b x s : R)
    (hs : s ^ 2 = 3) :
    P4 b x = (x ^ 3 + b * (1 - s) ^ 3) * (x ^ 3 + b * (1 + s) ^ 3) := by
  dsimp only [P4]
  calc
    x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2
        = x ^ 6 + b * x ^ 3 * (2 + 6 * 3) + b ^ 2 * (1 - 3) ^ 3 := by ring
    _ = x ^ 6 + b * x ^ 3 * (2 + 6 * s ^ 2) + b ^ 2 * (1 - s ^ 2) ^ 3 := by rw [← hs]
    _ = (x ^ 3 + b * (1 - s) ^ 3) * (x ^ 3 + b * (1 + s) ^ 3) := by ring

/-- Any root of `P₄(b, x) = 0` with `6*b ≠ 0` forces `3` to be a square in `F`. -/
theorem j0_P4_root_implies_three_isSquare {F : Type*} [Field F] (b x : F)
    (h6 : (6 : F) ≠ 0) (hb : b ≠ 0) (hroot : P4 b x = 0) :
    IsSquare (3 : F) := by
  refine ⟨(x ^ 3 + 10 * b) / (6 * b), ?_⟩
  have h6b : 6 * b ≠ 0 := mul_ne_zero h6 hb
  have hsq : (x ^ 3 + 10 * b) ^ 2 = 3 * (6 * b) ^ 2 := by
    have hcs := j0_P4_completed_square b x
    rw [hroot] at hcs
    linear_combination -hcs
  field_simp [h6b]
  linear_combination -hsq

/-- For any prime `p` with `p % 12 = 7`, `3` is a quadratic non-residue mod `p`,
hence `P₄(b, x) ≠ 0` for all `b ≠ 0` and all `x : ZMod p` (zero `𝔽_p`-rational
order-4 points on every `j = 0` curve `E_b / 𝔽_p`). -/
theorem j0_P4_no_roots_mod_12_eq_7 (p : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (b x : ZMod p) (hb : b ≠ 0) :
    P4 b x ≠ 0 := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hd
    omega
  have h6ne : (6 : ZMod p) ≠ 0 := by
    have : (6 : ZMod p) = 2 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero h2ne h3ne
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hqr : legendreSym 3 (p : ℤ) * legendreSym p (3 : ℤ) = (-1) ^ (p / 2 * (3 / 2)) := by
    simpa using legendreSym.quadratic_reciprocity (p := p) (q := 3) hp2 (by decide) hp3
  have hmod3 : (p : ℤ) % 3 = 1 := by omega
  have hleg3p : legendreSym 3 (p : ℤ) = 1 := by
    rw [legendreSym.mod]
    simpa [hmod3] using legendreSym.at_one 3
  have hodd : Odd (p / 2 * (3 / 2)) := by
    refine ⟨3 * (p / 12) + 1, ?_⟩
    omega
  have hpow : (-1 : ℤ) ^ (p / 2 * (3 / 2)) = -1 := hodd.neg_one_pow
  have hleg : legendreSym p (3 : ℤ) = -1 := by
    rw [hleg3p, hpow, one_mul] at hqr
    exact hqr
  have hnsq : ¬ IsSquare (3 : ZMod p) := by
    have hiff := (legendreSym.eq_neg_one_iff p (a := (3 : ℤ))).mp hleg
    simpa using hiff
  intro hroot
  exact hnsq (j0_P4_root_implies_three_isSquare b x h6ne hb hroot)

/-- Certifies `p ≡ 7 (mod 12)` for both secp256k1 and BLS12-381 base field primes. -/
theorem secp256k1_bls12_381_p_mod_12 :
    (0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F : ℕ) % 12 = 7 ∧
    (0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab : ℕ) % 12 = 7 := by
  norm_num

end J0FourTorsion
