import Mathlib

/-!
# SEC1 / Zcash Canonical Elliptic-Curve Point Compression & Decompression (`p ≡ 3 mod 4`),
# `j = 0` `G_6`-Orbit Quotient Compression, and Quadratic-Twist Verification

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **SEC1 Canonical Sign-Bit Point Compression (`p = 4*k + 3`, e.g. `secp256k1`, `BLS12-381`, `BN254`)**:
   - Exact `p ≡ 3 mod 4` square root `sqrt3mod4 k a = a ^ (k + 1)`:
     - `sqrt3mod4_sq_eq`: for ANY square `a = y^2` in `ZMod p` (`p = 4*k + 3` prime),
       `(sqrt3mod4 k a) ^ 2 = a`!
     - `sqrt3mod4_is_pm`: `sqrt3mod4 k (y ^ 2) = y ∨ sqrt3mod4 k (y ^ 2) = -y`!
   - Parity sign bit `yParity (y : ZMod p) : Bool := (y.val % 2 == 1)`:
     - `neg_flips_parity`: for odd prime `p` and `y ≠ 0`, `yParity (-y) = !yParity y`!
     - `y_unique_from_sq_and_parity`: two elements `y1, y2 : ZMod p` with `y1^2 = y2^2` and
       `yParity y1 = yParity y2` MUST be equal (`y1 = y2`)!
   - **Exact SEC1 Compress-Decompress Bijection (`sec1_decompress_compress_exact`)**:
     for EVERY point `(x, y)` on `y^2 = x^3 + a*x + b` over `ZMod p` (`p = 4*k + 3` prime),
     `sec1Decompress a b k (sec1Compress x y) = (x, y)` (lossless 50% bandwidth compression!)
     AND `sec1Decompress` ALWAYS lands on `y^2 = x^3 + a*x + b` whenever `IsSquare (x^3 + a*x + b)`!
2. **Quadratic-Twist Completeness Dichotomy (`y^2 = x^3 + a*x + b` vs `d * y^2 = x^3 + a*x + b`)**:
   - For any non-square `d` in finite field `F` (`¬ IsSquare d`) and EVERY `x : F`, EITHER
     `x^3 + a*x + b` is a square (point on `E`) OR `d⁻¹ * (x^3 + a*x + b)` is a square
     (point on the quadratic twist `E^d`) (`quadratic_twist_partition_exact`), certifying
     invalid-curve / twist-security checks!
3. **`j = 0` Complete `G_6`-Orbit Quotient Compression (`x^3` Invariant)**:
   - On `y^2 = x^3 + b` (`j = 0`), two points `(x1, y1)` and `(x2, y2)` lie in the same
     `G_6 = ⟨(x, y) ↦ (ω*x, -y)⟩` CM orbit IF AND ONLY IF `x1 ^ 3 = x2 ^ 3` (`j0_g6_orbit_iff_cube_eq`)!
-/

namespace SEC1Compression

/-! ## Section 1: SEC1 Canonical Sign-Bit Point Compression (p = 4*k + 3 Prime) -/

/-- Canonical `p = 4*k + 3` modular square root `a ^ (k + 1)` in `ZMod p`. -/
def sqrt3mod4 {p : ℕ} (k : ℕ) (a : ZMod p) : ZMod p :=
  a ^ (k + 1)

/-- **Exact `p = 4*k + 3` Square Root Correctness**:
    if `p = 4*k + 3` is prime and `a = y^2` in `ZMod p`, then `(sqrt3mod4 k a) ^ 2 = a`. -/
theorem sqrt3mod4_sq_eq {p : ℕ} [Fact p.Prime] (k : ℕ) (hp : p = 4 * k + 3) (y : ZMod p) :
    (sqrt3mod4 k (y ^ 2)) ^ 2 = y ^ 2 := by
  unfold sqrt3mod4
  by_cases hy : y = 0
  · subst hy; simp
  · rw [← pow_mul, ← pow_mul]
    have hexp : 2 * ((k + 1) * 2) = (p - 1) + 2 := by omega
    rw [hexp, pow_add, ZMod.pow_card_sub_one_eq_one hy, one_mul]

/-- `sqrt3mod4 k (y^2)` equals either `y` or `-y`. -/
theorem sqrt3mod4_eq_pm {p : ℕ} [Fact p.Prime] (k : ℕ) (hp : p = 4 * k + 3) (y : ZMod p) :
    sqrt3mod4 k (y ^ 2) = y ∨ sqrt3mod4 k (y ^ 2) = -y := by
  have hsq := sqrt3mod4_sq_eq k hp y
  have hfac : (sqrt3mod4 k (y ^ 2) - y) * (sqrt3mod4 k (y ^ 2) + y) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

/-- SEC1 canonical sign bit: LSB parity of canonical representative `y.val ∈ [0, p - 1]`. -/
def yParity {p : ℕ} (y : ZMod p) : Bool :=
  y.val % 2 == 1

/-- **Odd-Prime Negation Flips Canonical Parity**:
    for ANY odd prime `p` (`p % 2 = 1`) and ANY nonzero `y : ZMod p`, `yParity (-y) = !yParity y`. -/
theorem neg_flips_parity {p : ℕ} [Fact p.Prime] (hodd : p % 2 = 1) (y : ZMod p) (hy : y ≠ 0) :
    yParity (-y) = !yParity y := by
  unfold yParity
  have hval_ne : y.val ≠ 0 := by
    intro h0
    apply hy
    have := ZMod.natCast_zmod_val y
    rw [h0, Nat.cast_zero] at this
    exact this.symm
  have hlt : y.val < p := ZMod.val_lt y
  have hneg : (-y).val = p - y.val := by
    have h1 : (-y).val = (p - y.val) % p := by
      have hcast : ((-y : ZMod p) : ZMod p) = ((p - y.val : ℕ) : ZMod p) := by
        rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
      rw [hcast, ZMod.val_natCast]
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  rw [hneg]
  have hmod_cases : y.val % 2 = 0 ∨ y.val % 2 = 1 := by omega
  rcases hmod_cases with hm0 | hm1
  · have hsub_mod : (p - y.val) % 2 = 1 := by omega
    simp [hm0, hsub_mod]
  · have hsub_mod : (p - y.val) % 2 = 0 := by omega
    simp [hm1, hsub_mod]

/-- **Uniqueness of `y` from `y^2` and SEC1 Parity Bit**:
    over an odd prime `p`, if `y1^2 = y2^2` and `yParity y1 = yParity y2`, then `y1 = y2`. -/
theorem y_unique_from_sq_and_parity {p : ℕ} [Fact p.Prime] (hodd : p % 2 = 1)
    (y1 y2 : ZMod p) (hsq : y1 ^ 2 = y2 ^ 2) (hpar : yParity y1 = yParity y2) :
    y1 = y2 := by
  have hfac : (y1 - y2) * (y1 + y2) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact sub_eq_zero.mp h1
  · have hneg : y1 = -y2 := eq_neg_of_add_eq_zero_left h2
    by_cases hy2 : y2 = 0
    · rw [hneg, hy2, neg_zero]
    · exfalso
      rw [hneg, neg_flips_parity hodd y2 hy2] at hpar
      cases hp2 : yParity y2 <;> simp_all

/-- SEC1 compressed point encoding `(x, yParity y)`. -/
def sec1Compress {p : ℕ} (x y : ZMod p) : ZMod p × Bool :=
  (x, yParity y)

/-- SEC1 point decompression on `y^2 = x^3 + a*x + b` for `p = 4*k + 3`. -/
def sec1Decompress {p : ℕ} (a b : ZMod p) (k : ℕ) (enc : ZMod p × Bool) : ZMod p × ZMod p :=
  let r := sqrt3mod4 k (enc.1 ^ 3 + a * enc.1 + b)
  let y := if yParity r = enc.2 then r else -r
  (enc.1, y)

/-- **SEC1 Lossless Round-Trip Compression Theorem**:
    for EVERY affine point `(x, y)` on `y^2 = x^3 + a*x + b` over `ZMod p` (`p = 4*k + 3` prime),
    `sec1Decompress a b k (sec1Compress x y) = (x, y)`! -/
theorem sec1_decompress_compress_exact {p : ℕ} [Fact p.Prime] (k : ℕ) (hp : p = 4 * k + 3)
    (a b x y : ZMod p) (hE : y ^ 2 = x ^ 3 + a * x + b) :
    sec1Decompress a b k (sec1Compress x y) = (x, y) := by
  have hodd : p % 2 = 1 := by omega
  unfold sec1Decompress sec1Compress
  dsimp only
  rw [← hE]
  set r : ZMod p := sqrt3mod4 k (y ^ 2)
  have hr_sq : r ^ 2 = y ^ 2 := sqrt3mod4_sq_eq k hp y
  refine Prod.ext rfl ?_
  by_cases hpar : yParity r = yParity y
  · simp only [hpar, ↓reduceIte]
    exact y_unique_from_sq_and_parity hodd r y hr_sq hpar
  · simp only [hpar, ↓reduceIte]
    have hr_ne : r ≠ 0 := by
      intro hr0
      rw [hr0] at hr_sq
      have hy0 : y = 0 := by
        have : y * y = 0 := by linear_combination -hr_sq
        exact (mul_eq_zero.mp this).elim id id
      rw [hr0, hy0] at hpar
      exact hpar rfl
    have hneg_par : yParity (-r) = yParity y := by
      rw [neg_flips_parity hodd r hr_ne]
      cases h1 : yParity r <;> cases h2 : yParity y <;> simp_all
    have hneg_sq : (-r) ^ 2 = y ^ 2 := by rw [neg_sq]; exact hr_sq
    exact y_unique_from_sq_and_parity hodd (-r) y hneg_sq hneg_par

/-- **SEC1 Decompression Always Lands on Curve Whenever RHS Is a Square**:
    for any `x : ZMod p` (`p = 4*k + 3` prime) with `IsSquare (x^3 + a*x + b)` and any bit `sgn`,
    `sec1Decompress a b k (x, sgn)` satisfies `y^2 = x^3 + a*x + b`! -/
theorem sec1_decompress_on_curve {p : ℕ} [Fact p.Prime] (k : ℕ) (hp : p = 4 * k + 3)
    (a b x : ZMod p) (sgn : Bool) (hsq : IsSquare (x ^ 3 + a * x + b)) :
    (sec1Decompress a b k (x, sgn)).2 ^ 2 = x ^ 3 + a * x + b := by
  rcases hsq with ⟨y, hy⟩
  have hy2 : x ^ 3 + a * x + b = y ^ 2 := by rw [hy, sq]
  unfold sec1Decompress
  dsimp only
  rw [hy2]
  split_ifs
  · exact sqrt3mod4_sq_eq k hp y
  · rw [neg_sq]
    exact sqrt3mod4_sq_eq k hp y

/-! ## Section 2: Quadratic-Twist Completeness Dichotomy (Invalid-Curve Security) -/

/-- Over any finite field `F`, the product of two non-squares is a square. -/
private lemma finiteField_mul_isSquare_of_not_isSquare {F : Type*} [Field F] [Fintype F]
    {u v : F} (hu : ¬ IsSquare u) (hv : ¬ IsSquare v) :
    IsSquare (u * v) := by
  have hu0 : u ≠ 0 := fun h => hu ⟨0, by simp [h]⟩
  have hv0 : v ≠ 0 := fun h => hv ⟨0, by simp [h]⟩
  rcases IsCyclic.exists_generator (α := Fˣ) with ⟨g, hg⟩
  rcases hg (Units.mk0 u hu0) with ⟨ku, hku⟩
  rcases hg (Units.mk0 v hv0) with ⟨kv, hkv⟩
  have hku_odd : ¬ Even ku := by
    rintro ⟨m, hm⟩
    apply hu
    refine ⟨((g ^ m : Fˣ) : F), ?_⟩
    have h1 : (g ^ ku : Fˣ) = g ^ m * g ^ m := by rw [hm, zpow_add]
    have h2 : u = ((g ^ ku : Fˣ) : F) := by
      have := congrArg (fun w : Fˣ => (w : F)) hku
      simpa using this.symm
    rw [h2, h1, Units.val_mul]
  have hkv_odd : ¬ Even kv := by
    rintro ⟨m, hm⟩
    apply hv
    refine ⟨((g ^ m : Fˣ) : F), ?_⟩
    have h1 : (g ^ kv : Fˣ) = g ^ m * g ^ m := by rw [hm, zpow_add]
    have h2 : v = ((g ^ kv : Fˣ) : F) := by
      have := congrArg (fun w : Fˣ => (w : F)) hkv
      simpa using this.symm
    rw [h2, h1, Units.val_mul]
  have hsum_even : Even (ku + kv) := by
    rw [Int.even_iff] at hku_odd hkv_odd ⊢
    omega
  rcases hsum_even with ⟨m, hm⟩
  refine ⟨((g ^ m : Fˣ) : F), ?_⟩
  have h1 : (g ^ (ku + kv) : Fˣ) = g ^ m * g ^ m := by rw [hm, zpow_add]
  have hu_eq : u = ((g ^ ku : Fˣ) : F) := by
    have := congrArg (fun w : Fˣ => (w : F)) hku
    simpa using this.symm
  have hv_eq : v = ((g ^ kv : Fˣ) : F) := by
    have := congrArg (fun w : Fˣ => (w : F)) hkv
    simpa using this.symm
  rw [hu_eq, hv_eq, ← Units.val_mul, ← zpow_add, h1, Units.val_mul]

/-- **Quadratic-Twist Partition Theorem (Every `x ∈ F` Lies on `E` or Its Twist `E^d`)**:
    for any non-square `d : F` in a finite field `F` and ANY `x : F`, EITHER `x^3 + a*x + b`
    is a square (giving a point on `E : y^2 = x^3 + a*x + b`) OR `d * (x^3 + a*x + b)` is a
    square (giving a point `(d*x, y)` on the quadratic twist `E^d : y^2 = x^3 + a*d^2*x + b*d^3`)! -/
theorem quadratic_twist_partition_exact {F : Type*} [Field F] [Fintype F]
    (a b d x : F) (hd : ¬ IsSquare d) :
    IsSquare (x ^ 3 + a * x + b) ∨ IsSquare ((d * x) ^ 3 + (a * d ^ 2) * (d * x) + b * d ^ 3) := by
  by_cases h : IsSquare (x ^ 3 + a * x + b)
  · exact Or.inl h
  · right
    have hprod : IsSquare (d * (x ^ 3 + a * x + b)) :=
      finiteField_mul_isSquare_of_not_isSquare hd h
    rcases hprod with ⟨s, hs⟩
    refine ⟨d * s, ?_⟩
    calc (d * x) ^ 3 + a * d ^ 2 * (d * x) + b * d ^ 3
        = d ^ 2 * (d * (x ^ 3 + a * x + b)) := by ring
      _ = d ^ 2 * (s * s) := by rw [hs]
      _ = d * s * (d * s) := by ring

/-! ## Section 3: j = 0 Complete G_6-Orbit Quotient Compression (x^3 Invariant) -/

/-- **`j = 0` Complete `G_6`-Orbit Equivalence (`x1^3 = x2^3`)**:
    over ANY field `F` with a primitive cube root of unity `ω` (`ω^2 + ω + 1 = 0`), two affine
    points `(x1, y1)` and `(x2, y2)` on `y^2 = x^3 + b` have `x1 ^ 3 = x2 ^ 3` IF AND ONLY IF
    `(x2, y2)` is one of the `6` `G_6` CM-automorphism images `(ω^i * x1, ±y1)` (`i ∈ {0, 1, 2}`)! -/
theorem j0_g6_orbit_iff_cube_eq {F : Type*} [Field F] (b ω x1 y1 x2 y2 : F)
    (hω : ω ^ 2 + ω + 1 = 0) (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b) :
    x1 ^ 3 = x2 ^ 3 ↔
      ((x2 = x1 ∨ x2 = ω * x1 ∨ x2 = ω ^ 2 * x1) ∧ (y2 = y1 ∨ y2 = -y1)) := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  constructor
  · intro hcube
    have hx_fac : (x2 - x1) * (x2 - ω * x1) * (x2 - ω ^ 2 * x1) = 0 := by
      have hid : (x2 - x1) * (x2 - ω * x1) * (x2 - ω ^ 2 * x1) =
          (x2 ^ 3 - x1 ^ 3) - (x2 ^ 2 * x1 - x2 * x1 ^ 2) * (ω ^ 2 + ω + 1) +
            x2 * x1 ^ 2 * (ω ^ 3 - 1) - x1 ^ 3 * (ω ^ 3 - 1) := by ring
      rw [hid, hω, hω3]
      linear_combination -hcube
    have hx_or : x2 = x1 ∨ x2 = ω * x1 ∨ x2 = ω ^ 2 * x1 := by
      rcases mul_eq_zero.mp hx_fac with h12 | h3
      · rcases mul_eq_zero.mp h12 with ha | hb
        · exact Or.inl (sub_eq_zero.mp ha)
        · exact Or.inr (Or.inl (sub_eq_zero.mp hb))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
    have hy_fac : (y2 - y1) * (y2 + y1) = 0 := by
      linear_combination h2 - h1 - hcube
    have hy_or : y2 = y1 ∨ y2 = -y1 := by
      rcases mul_eq_zero.mp hy_fac with ha | hb
      · exact Or.inl (sub_eq_zero.mp ha)
      · exact Or.inr (eq_neg_of_add_eq_zero_left hb)
    exact ⟨hx_or, hy_or⟩
  · rintro ⟨hx_or, _⟩
    rcases hx_or with rfl | rfl | rfl
    · rfl
    · linear_combination -(x1 ^ 3) * hω3
    · have hω6 : ω ^ 6 = 1 := by linear_combination (ω ^ 3 + 1) * hω3
      linear_combination -(x1 ^ 3) * hω6

end SEC1Compression
