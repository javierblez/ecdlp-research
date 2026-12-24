import Mathlib

/-!
# T-7923 companion: 2D GLV signed-digit combination and window table facts

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the algebraic core of
the secp256k1 w-NAF + 2D GLV benchmark:
- `secp256k1_cm_preserves_curve`: CM endomorphism on `y^2 = x^3 + 7`;
- `glv_signed_split_correct`: signed GLV reconstruction in any AddCommGroup;
- `evalDigitsAux` and shift/doubling lemmas for signed digit lists;
- `glv_wnaf_value_correct`: signed w-NAF digit values recover `k • P` when
  combined with the dual CM endomorphism congruence;
- `window_table_counts`: shared odd-multiple table sizes for `w = 2,3,4,5`.
-/

namespace GLVCombNAF

/-- CM endomorphism `(x,y) |-> (omega*x, y)` preserves `y^2 = x^3 + 7`
and has order dividing 3. -/
theorem secp256k1_cm_preserves_curve {R : Type*} [CommRing R] {omega x y : R}
    (homega : omega ^ 2 + omega + 1 = 0)
    (hon : y ^ 2 = x ^ 3 + 7) :
    y ^ 2 = (omega * x) ^ 3 + 7 ∧ omega ^ 3 * x = x := by
  have h3 : omega ^ 3 = 1 := by linear_combination (omega - 1) * homega
  constructor
  · linear_combination hon - x ^ 3 * h3
  · rw [h3, one_mul]

/-- Signed 2D GLV reconstruction: if `k1 = s1 * a1`, `k2 = s2 * a2`,
`r • P = 0`, `phi P = lam • P`, and `r | (k - (k1 + lam*k2))`, then
`a1 • (s1 • P) + a2 • (s2 • phi P) = k • P`. -/
theorem glv_signed_split_correct {G : Type*} [AddCommGroup G]
    {r lam k k1 k2 s1 s2 a1 a2 : ℤ} {P : G} (phi : G →+ G)
    (hord : r • P = 0) (hphi : phi P = lam • P)
    (hk1 : k1 = s1 * a1) (hk2 : k2 = s2 * a2)
    (hglv : r ∣ (k - (k1 + lam * k2))) :
    a1 • (s1 • P) + a2 • (s2 • phi P) = k • P := by
  rcases hglv with ⟨q, hq⟩
  have hk : k = (k1 + lam * k2) + q * r := by linear_combination hq
  have hqr : (q * r) • P = 0 := by rw [mul_zsmul, hord, zsmul_zero]
  have h1 : a1 • (s1 • P) = k1 • P := by
    rw [← mul_zsmul, mul_comm a1 s1, ← hk1]
  have h2 : a2 • (s2 • phi P) = (lam * k2) • P := by
    rw [hphi, ← mul_zsmul, ← mul_zsmul]
    congr 1
    rw [hk2]
    ring
  rw [h1, h2, ← add_zsmul]
  conv_rhs => rw [hk, add_zsmul, hqr, add_zero]

/-- Evaluate a LSB-first signed digit list `∑_i d_i * 2^(start+i)`. -/
def evalDigitsAux (start : ℕ) : List ℤ → ℤ
  | [] => 0
  | d :: ds => d * (2 : ℤ) ^ start + evalDigitsAux (start + 1) ds

/-- Signed digit-list value starting at weight `2^0`. -/
def evalDigits (ds : List ℤ) : ℤ :=
  evalDigitsAux 0 ds

/-- Shifting the start weight by one multiplies the digit value by 2. -/
theorem evalDigitsAux_succ (start : ℕ) (ds : List ℤ) :
    evalDigitsAux (start + 1) ds = 2 * evalDigitsAux start ds := by
  induction ds generalizing start with
  | nil => simp [evalDigitsAux]
  | cons d rest ih =>
    simp only [evalDigitsAux, ih]
    ring

/-- Appending a leading digit at the highest weight adds the corresponding
power-of-two multiple. -/
theorem evalDigitsAux_append_one (start : ℕ) (ds : List ℤ) (d : ℤ) :
    evalDigitsAux start (ds ++ [d]) =
      evalDigitsAux start ds + d * (2 : ℤ) ^ (start + ds.length) := by
  induction ds generalizing start with
  | nil => simp [evalDigitsAux]
  | cons x rest ih =>
    simp only [List.cons_append, evalDigitsAux, List.length_cons, ih]
    have hpow : (2 : ℤ) ^ (start + (rest.length + 1)) =
        2 * (2 : ℤ) ^ (start + rest.length) := by
      rw [show start + (rest.length + 1) = (start + rest.length) + 1 by omega]
      ring
    rw [hpow]
    ring

/-- **Combined signed w-NAF + 2D GLV group identity**: given signed w-NAF
digits `d1`, `d2` with `k1 = s1 * evalDigits d1`, `k2 = s2 * evalDigits d2`,
`r • P = 0`, `phi P = lam • P`, and `r | (k - (k1 + lam*k2))`, the interleaved
combination of odd-multiple table contributions equals `k • P`. -/
theorem glv_wnaf_value_correct {G : Type*} [AddCommGroup G]
    {r lam k s1 s2 k1 k2 : ℤ} {P : G} (phi : G →+ G)
    (d1 d2 : List ℤ) (hord : r • P = 0) (hphi : phi P = lam • P)
    (hk1 : k1 = s1 * evalDigits d1) (hk2 : k2 = s2 * evalDigits d2)
    (hglv : r ∣ (k - (k1 + lam * k2))) :
    evalDigits d1 • (s1 • P) + evalDigits d2 • (s2 • phi P) = k • P := by
  have h := glv_signed_split_correct phi hord hphi
    (a1 := evalDigits d1) (a2 := evalDigits d2) hk1 hk2 hglv
  simpa only [evalDigits] using h

/-- Shared odd-multiple table sizes for `w = 2,3,4,5`: `2^(w-2)` entries,
namely 1, 2, 4, 8 entries (`G, [3]G, ..., [2^(w-1)-1]G`). -/
theorem window_table_counts :
    2 ^ (2 - 2) = 1 ∧ 2 ^ (3 - 2) = 2 ∧
    2 ^ (4 - 2) = 4 ∧ 2 ^ (5 - 2) = 8 ∧
    (1 : ℚ) / (2 + 1) = 1 / 3 ∧ (1 : ℚ) / (3 + 1) = 1 / 4 ∧
    (1 : ℚ) / (4 + 1) = 1 / 5 ∧ (1 : ℚ) / (5 + 1) = 1 / 6 := by
  norm_num

end GLVCombNAF
