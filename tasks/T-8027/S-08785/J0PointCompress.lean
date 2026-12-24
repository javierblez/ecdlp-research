import Mathlib

/-!
# T-8027 (J0-PointCompress.1): Lean 4 Formalization of `p ≡ 3 (mod 4)` Decompression,
# Twist Detection, SEC 1 Parity Selection, and `j = 0` CM Parity Invariance

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) proving:

1. `p3mod4_sqrt_qr` & `p3mod4_sqrt_of_isSquare`: for prime `p = 4*m + 3`,
   if `a : ZMod p` satisfies `a^(2*m + 1) = 1` (or `IsSquare a`), then
   `y = a^(m + 1)` satisfies `y^2 = a`.
2. `p3mod4_sqrt_nqr` & `p3mod4_not_square_of_nqr`: for prime `p = 4*m + 3`,
   if `a^(2*m + 1) = -1` (quadratic non-residue / twist coordinate), then
   `(a^(m + 1))^2 = -a` and `¬ IsSquare a` (exact twist detection: `-a` is a
   square while `a` is not).
3. `p3mod4_euler_both_dvd_two`, `p3mod4_euler_disjoint`, and
   `p3mod4_neg_one_not_square`: over `ℤ`, `p ∣ (a^(2*m + 1) - 1) →
   p ∣ (a^(2*m + 1) + 1) → p ∣ 2` (impossible for odd primes `p > 2`), and
   consequently `-1` is never a square in `ZMod (4*m + 3)`.
4. `sec1_parity_and_square`: for odd prime `p`, nonzero `y : ZMod p` with
   `y^2 = a`, and any parity bit `bit ∈ {0, 1}`, `y` and `-y` have opposite
   least-significant bits (`y.val % 2 + (-y).val % 2 = 1`), and `sec1Select y bit`
   returns the unique square root of `a` whose canonical residue has parity `bit`.
5. `j0_cm_rhs_invariant`: on `j = 0` curves `Y^2 = X^3 + b` over any `CommRing R`
   with `β^3 = 1`, `(β * x)^3 + b = x^3 + b`, so `φ(x, y) = (β * x, y)` preserves
   both the curve equation and the `y`-coordinate (hence the SEC 1 parity bit
   across the entire 3-element CM orbit `{(x, y), (β*x, y), (β^2*x, y)}`).
-/

namespace J0PointCompress

section DivisibilityAndNegOne

/-- **Euler criterion divisibility disjointness over `ℤ`**:
if `p ∣ (a^(2*m + 1) - 1)` and `p ∣ (a^(2*m + 1) + 1)`, then `p ∣ 2`. -/
theorem p3mod4_euler_both_dvd_two (p a : ℤ) (m : ℕ)
    (h1 : p ∣ a ^ (2 * m + 1) - 1)
    (h2 : p ∣ a ^ (2 * m + 1) + 1) :
    p ∣ 2 := by
  have hsub : p ∣ (a ^ (2 * m + 1) + 1) - (a ^ (2 * m + 1) - 1) :=
    dvd_sub h2 h1
  have htwo : (a ^ (2 * m + 1) + 1) - (a ^ (2 * m + 1) - 1) = 2 := by ring
  rw [htwo] at hsub
  exact hsub

/-- For any odd prime `p > 2` (in particular any prime `p = 4*m + 3`),
`p` cannot simultaneously divide `a^(2*m + 1) - 1` and `a^(2*m + 1) + 1`. -/
theorem p3mod4_euler_disjoint (p : ℕ) (_hp : p.Prime) (hp2 : 2 < p)
    (a : ℤ) (m : ℕ)
    (h1 : (p : ℤ) ∣ a ^ (2 * m + 1) - 1)
    (h2 : (p : ℤ) ∣ a ^ (2 * m + 1) + 1) :
    False := by
  have hdvd : (p : ℤ) ∣ (2 : ℤ) := p3mod4_euler_both_dvd_two p a m h1 h2
  have hnat : p ∣ 2 := Int.ofNat_dvd.mp hdvd
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hnat
  omega

/-- Over any prime field `ZMod p` with `p = 4*m + 3`, `-1` is never a square:
there is no `y : ZMod p` with `y^2 = -1`. -/
theorem p3mod4_neg_one_not_square {p m : ℕ} [Fact p.Prime]
    (hp : p = 4 * m + 3) (y : ZMod p) :
    y ^ 2 ≠ -1 := by
  intro hy
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hy
    have h10 : (1 : ZMod p) = 0 := by linear_combination hy
    exact one_ne_zero h10
  have hflt : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy_ne
  have hsub : p - 1 = 2 * (2 * m + 1) := by omega
  rw [hsub, pow_mul, hy] at hflt
  have hodd : (-1 : ZMod p) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [hodd] at hflt
  have h2z : (2 : ZMod p) = 0 := by linear_combination -hflt
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

end DivisibilityAndNegOne

section P3Mod4Decompression

variable {p m : ℕ} [Fact p.Prime]

/-- **`p ≡ 3 (mod 4)` square root formula for quadratic residues**:
if `a^(2*m + 1) = 1` in `ZMod p`, then `(a^(m + 1))^2 = a`. -/
theorem p3mod4_sqrt_qr (a : ZMod p) (hqr : a ^ (2 * m + 1) = 1) :
    (a ^ (m + 1)) ^ 2 = a := by
  calc
    (a ^ (m + 1)) ^ 2 = a ^ ((m + 1) * 2) := by rw [← pow_mul]
    _ = a ^ ((2 * m + 1) + 1) := by ring_nf
    _ = a ^ (2 * m + 1) * a := by rw [pow_succ]
    _ = 1 * a := by rw [hqr]
    _ = a := one_mul a

/-- **Unconditional square-root decompression for all squares on `p = 4*m + 3`**
(including `a = 0`): if `IsSquare a`, then `(a^(m + 1))^2 = a`. -/
theorem p3mod4_sqrt_of_isSquare (hp : p = 4 * m + 3) (a : ZMod p) (hs : IsSquare a) :
    (a ^ (m + 1)) ^ 2 = a := by
  by_cases ha : a = 0
  · rw [ha, zero_pow (Nat.succ_ne_zero m), zero_pow (by decide : 2 ≠ 0)]
  · rcases hs with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hr; exact ha hr
    have hflt : r ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr_ne
    have hqr : a ^ (2 * m + 1) = 1 := by
      have hsq : a = r ^ 2 := by rw [hr, sq]
      rw [hsq, ← pow_mul, show 2 * (2 * m + 1) = p - 1 by omega]
      exact hflt
    exact p3mod4_sqrt_qr a hqr

/-- **`p ≡ 3 (mod 4)` twist-detection identity for quadratic non-residues**:
if `a^(2*m + 1) = -1` in `ZMod p`, then `(a^(m + 1))^2 = -a`
(so the decompressed candidate squares to `-a`, certifying the quadratic twist). -/
theorem p3mod4_sqrt_nqr (a : ZMod p) (hnqr : a ^ (2 * m + 1) = -1) :
    (a ^ (m + 1)) ^ 2 = -a := by
  calc
    (a ^ (m + 1)) ^ 2 = a ^ ((m + 1) * 2) := by rw [← pow_mul]
    _ = a ^ ((2 * m + 1) + 1) := by ring_nf
    _ = a ^ (2 * m + 1) * a := by rw [pow_succ]
    _ = (-1) * a := by rw [hnqr]
    _ = -a := by ring

/-- **Soundness of twist rejection**: on prime `p = 4*m + 3`, if `a^(2*m + 1) = -1`,
then `a` is not a square in `ZMod p` (and `-a` is a square, witnessed by `a^(m + 1)`). -/
theorem p3mod4_not_square_of_nqr (hp : p = 4 * m + 3) (a : ZMod p)
    (hnqr : a ^ (2 * m + 1) = -1) :
    ¬ IsSquare a ∧ IsSquare (-a) := by
  refine ⟨?_, ⟨a ^ (m + 1), by rw [← sq]; exact (p3mod4_sqrt_nqr a hnqr).symm⟩⟩
  intro hs
  have h1 : (a ^ (m + 1)) ^ 2 = a := p3mod4_sqrt_of_isSquare hp a hs
  have h2 : (a ^ (m + 1)) ^ 2 = -a := p3mod4_sqrt_nqr a hnqr
  have h2a : (2 : ZMod p) * a = 0 := by linear_combination h2 - h1
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have ha0 : a = 0 := (mul_eq_zero.mp h2a).resolve_left h2ne
  rw [ha0, zero_pow (Nat.succ_ne_zero (2 * m))] at hnqr
  have h10 : (1 : ZMod p) = 0 := by linear_combination hnqr
  exact one_ne_zero h10

/-- **Complete Euler dichotomy for decompression on `p = 4*m + 3`**:
for every `a : ZMod p`, either `IsSquare a` (and `(a^(m + 1))^2 = a`)
or `¬ IsSquare a` (and `(a^(m + 1))^2 = -a`). -/
theorem p3mod4_decompression_dichotomy (hp : p = 4 * m + 3) (a : ZMod p) :
    (IsSquare a ∧ (a ^ (m + 1)) ^ 2 = a) ∨
    (¬ IsSquare a ∧ (a ^ (m + 1)) ^ 2 = -a) := by
  by_cases ha : a = 0
  · left
    exact ⟨⟨0, by simp [ha]⟩, by rw [ha, zero_pow (Nat.succ_ne_zero m), zero_pow (by decide : 2 ≠ 0)]⟩
  · have hflt : a ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
    have hsub : p - 1 = (2 * m + 1) * 2 := by omega
    rw [hsub, pow_mul] at hflt
    have hfac : (a ^ (2 * m + 1) - 1) * (a ^ (2 * m + 1) + 1) = 0 := by
      linear_combination hflt
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left
      have hqr : a ^ (2 * m + 1) = 1 := sub_eq_zero.mp h1
      have hsq : (a ^ (m + 1)) ^ 2 = a := p3mod4_sqrt_qr a hqr
      exact ⟨⟨a ^ (m + 1), by rw [← sq]; exact hsq.symm⟩, hsq⟩
    · right
      have hnqr : a ^ (2 * m + 1) = -1 := by linear_combination h2
      exact ⟨(p3mod4_not_square_of_nqr hp a hnqr).1, p3mod4_sqrt_nqr a hnqr⟩

end P3Mod4Decompression

section SEC1Parity

/-- SEC 1 canonical parity selector on `ZMod p`: selects `y` if `y.val % 2 = bit`,
otherwise `-y`. -/
def sec1Select {p : ℕ} (y : ZMod p) (bit : ℕ) : ZMod p :=
  if y.val % 2 = bit then y else -y

/-- **SEC 1 parity complement and square preservation**:
for any odd prime `p`, nonzero `y : ZMod p`, and `bit ∈ {0, 1}` (`bit < 2`):
1. `(-y)^2 = y^2`;
2. `y` and `-y` are distinct (`y ≠ -y`) and have opposite canonical parities
   (`y.val % 2 + (-y).val % 2 = 1`);
3. `sec1Select y bit` preserves the square (`(sec1Select y bit)^2 = y^2`) and
   achieves the exact requested parity (`(sec1Select y bit).val % 2 = bit`);
4. Any `z : ZMod p` with `z^2 = y^2` and `z.val % 2 = bit` equals `sec1Select y bit`. -/
theorem sec1_parity_and_square {p : ℕ} [Fact p.Prime] (hp_odd : p % 2 = 1)
    (y : ZMod p) (hy : y ≠ 0) (bit : ℕ) (hbit : bit < 2) :
    (-y) ^ 2 = y ^ 2 ∧
    y ≠ -y ∧
    y.val % 2 + (-y).val % 2 = 1 ∧
    (sec1Select y bit) ^ 2 = y ^ 2 ∧
    (sec1Select y bit).val % 2 = bit ∧
    (∀ z : ZMod p, z ^ 2 = y ^ 2 → z.val % 2 = bit → z = sec1Select y bit) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
  have hyval_pos : 0 < y.val := by
    by_contra h0
    have hv0 : y.val = 0 := by omega
    exact hy ((ZMod.val_eq_zero y).mp hv0)
  have hyval_lt : y.val < p := y.val_lt
  have hneg_val : (-y).val = p - y.val := by
    rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
  have hparity_sum : y.val % 2 + (-y).val % 2 = 1 := by
    rw [hneg_val]
    omega
  have hne : y ≠ -y := by
    intro heq
    have hval_eq : y.val = (-y).val := congrArg ZMod.val heq
    omega
  have hneg_sq : (-y) ^ 2 = y ^ 2 := by ring
  have hsel_sq : (sec1Select y bit) ^ 2 = y ^ 2 := by
    dsimp only [sec1Select]
    split_ifs
    · rfl
    · ring
  have hsel_par : (sec1Select y bit).val % 2 = bit := by
    dsimp only [sec1Select]
    split_ifs with h
    · exact h
    · omega
  have huniq : ∀ z : ZMod p, z ^ 2 = y ^ 2 → z.val % 2 = bit → z = sec1Select y bit := by
    intro z hz2 hzpar
    have hfac : (z - y) * (z + y) = 0 := by linear_combination hz2
    rcases mul_eq_zero.mp hfac with hzy | hzny
    · have hzeq : z = y := sub_eq_zero.mp hzy
      subst hzeq
      dsimp only [sec1Select]
      rw [if_pos hzpar]
    · have hzeq : z = -y := by linear_combination hzny
      subst hzeq
      dsimp only [sec1Select]
      have hne_par : y.val % 2 ≠ bit := by omega
      rw [if_neg hne_par]
  exact ⟨hneg_sq, hne, hparity_sum, hsel_sq, hsel_par, huniq⟩

end SEC1Parity

section J0CMInvariance

/-- **`j = 0` CM right-hand-side invariance**:
for any commutative ring `R` and cube root of unity `β` (`β^3 = 1`),
the endomorphism action `x ↦ β * x` leaves `x^3 + b` invariant, hence
`(β * x, y)` lies on `Y^2 = X^3 + b` iff `(x, y)` does, with identical `y`
(preserving SEC 1 parity across the 3-element CM orbit). -/
theorem j0_cm_rhs_invariant {R : Type*} [CommRing R] (b β x : R) (hβ : β ^ 3 = 1) :
    (β * x) ^ 3 + b = x ^ 3 + b := by
  calc
    (β * x) ^ 3 + b = β ^ 3 * x ^ 3 + b := by ring
    _ = 1 * x ^ 3 + b := by rw [hβ]
    _ = x ^ 3 + b := by ring

/-- **Full 3-element CM orbit curve & SEC 1 parity invariance on `j = 0`**:
for `β^3 = 1` in `ZMod p`, all three points `(x, y)`, `(β * x, y)`, and `(β^2 * x, y)`
satisfy the exact same curve equation `y^2 = X^3 + b` and share the exact same
SEC 1 parity bit `y.val % 2`. -/
theorem j0_cm_orbit_curve_and_parity {p : ℕ} (b β x y : ZMod p) (hβ : β ^ 3 = 1)
    (hon : y ^ 2 = x ^ 3 + b) :
    y ^ 2 = (β * x) ^ 3 + b ∧
    y ^ 2 = (β ^ 2 * x) ^ 3 + b ∧
    sec1Select y (y.val % 2) = y := by
  have hβ2 : (β ^ 2) ^ 3 = 1 := by
    calc (β ^ 2) ^ 3 = (β ^ 3) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hβ]
      _ = 1 := one_pow 2
  refine ⟨?_, ?_, ?_⟩
  · rw [j0_cm_rhs_invariant b β x hβ]; exact hon
  · rw [j0_cm_rhs_invariant b (β ^ 2) x hβ2]; exact hon
  · simp [sec1Select]

/-- Concrete verification that both secp256k1 and BLS12-381 base-field primes
satisfy `p % 4 = 3` (and `p % 12 = 7`), so `p = 4*m + 3` decompression and
CM cube-root orbits apply directly to both curves. -/
theorem secp256k1_bls12_381_p_mod_4 :
    (2 ^ 256 - 2 ^ 32 - 977) % 4 = 3 ∧
    (2 ^ 256 - 2 ^ 32 - 977) % 12 = 7 ∧
    4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787 % 4 = 3 ∧
    4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787 % 12 = 7 := by
  norm_num

end J0CMInvariance

end J0PointCompress
