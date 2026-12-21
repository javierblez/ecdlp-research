import Mathlib

/-!
# Brier-Joye (PKC 2002) Unified Short-Weierstrass Addition &
# Joye (CHES 2007) Regular Double-Add Constant-Time Scalar Multiplication on `j = 0` Curves

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Brier-Joye (PKC 2002) Unified Short-Weierstrass Slope & Addition Formula**:
   - Unified slope `bjLambda a x1 y1 x2 y2 = (x1^2 + x1*x2 + x2^2 + a) / (y1 + y2)`.
   - Exact equivalence with chord slope when `x1 ≠ x2` (`brier_joye_eq_chord`) and with tangent
     (doubling) slope when `(x1, y1) = (x2, y2)` (`brier_joye_eq_tangent`).
   - Unified curve-closure theorem (`brier_joye_on_curve`): proves in ONE unified proof that
     `(x3, y3)` lies on `y^2 = x^3 + a*x + b` for ALL curve pairs with `y1 + y2 ≠ 0`
     (both distinct addition AND doubling!).
   - Exact `j = 0` (`a = 0`) `G_6` CM automorphism equivariance (`brier_joye_j0_cm_equivariant`):
     `(ω*x1, y1) + (ω*x2, y2) = (ω*x3, y3)` whenever `ω^2 + ω + 1 = 0`.
2. **Joye (CHES 2007) Right-to-Left Regular Double-Add Constant-Time Ladder**:
   - Single branchless double-add operation per bit (`R_{1 - b} ← 2•R_{1 - b} + R_b`, ZERO dummy ops!).
   - Exact loop invariant (`joye_rtl_ladder_invariant`): after `j` bits,
     `R0 = (k % 2^j) • P` and `R1 = (2^j - k % 2^j) • P`.
   - Exact scalar-multiplication correctness (`joye_rtl_ladder_exact`: `R0 = k • P`) AND built-in
     fault-injection checksum (`joye_rtl_fault_checksum`: `R0 + R1 = 2^m • P`) for all `k < 2^m`.
3. **Left-to-Right Constant-Time Regular Ladder (Double-and-Add-Always with Differential Checksum)**:
   - Exact loop invariant (`ltr_regular_ladder_invariant`): `R0 = k • P` and `R1 = (k + 1) • P`
     with constant differential fault-detection invariant `R1 - R0 = P` (`ltr_regular_ladder_exact`).
-/

namespace BrierJoyeRegular

/-! ## Section 1: Brier-Joye (PKC 2002) Unified Short-Weierstrass Addition -/

/-- Brier-Joye unified slope `λ_BJ = (x1^2 + x1*x2 + x2^2 + a) / (y1 + y2)`. -/
noncomputable def bjLambda {F : Type*} [Field F] (a x1 y1 x2 y2 : F) : F :=
  (x1 ^ 2 + x1 * x2 + x2 ^ 2 + a) / (y1 + y2)

/-- Brier-Joye unified output `x3 = λ^2 - x1 - x2`. -/
noncomputable def bjX3 {F : Type*} [Field F] (a x1 y1 x2 y2 : F) : F :=
  (bjLambda a x1 y1 x2 y2) ^ 2 - x1 - x2

/-- Brier-Joye unified output `y3 = λ*(x1 - x3) - y1`. -/
noncomputable def bjY3 {F : Type*} [Field F] (a x1 y1 x2 y2 : F) : F :=
  bjLambda a x1 y1 x2 y2 * (x1 - bjX3 a x1 y1 x2 y2) - y1

/-- **Brier-Joye Unified Slope Equals Chord Slope** whenever `x1 ≠ x2` and `y1 + y2 ≠ 0`. -/
theorem brier_joye_eq_chord {F : Type*} [Field F] (a b x1 y1 x2 y2 : F)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b) (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hx : x2 - x1 ≠ 0) (hy : y1 + y2 ≠ 0) :
    bjLambda a x1 y1 x2 y2 = (y2 - y1) / (x2 - x1) := by
  unfold bjLambda
  rw [div_eq_div_iff hy hx]
  linear_combination h1 - h2

/-- **Brier-Joye Unified Slope Equals Tangent (Doubling) Slope** when `P1 = P2` (`2*y1 ≠ 0`). -/
theorem brier_joye_eq_tangent {F : Type*} [Field F] (a x1 y1 : F) :
    bjLambda a x1 y1 x1 y1 = (3 * x1 ^ 2 + a) / (2 * y1) := by
  unfold bjLambda
  congr 1 <;> ring

/-- **Brier-Joye Unified Curve-Closure Theorem (Addition & Doubling Simultaneously)**:
    for ANY `(x1, y1), (x2, y2)` on `y^2 = x^3 + a*x + b` with `y1 + y2 ≠ 0` (covering BOTH
    distinct-point addition AND point doubling without case-splitting!), `(bjX3, bjY3)` lies
    on `y^2 = x^3 + a*x + b`. -/
theorem brier_joye_on_curve {F : Type*} [Field F] (a b x1 y1 x2 y2 : F)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b) (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hy : y1 + y2 ≠ 0) :
    (bjY3 a x1 y1 x2 y2) ^ 2 =
      (bjX3 a x1 y1 x2 y2) ^ 3 + a * (bjX3 a x1 y1 x2 y2) + b := by
  set lam : F := bjLambda a x1 y1 x2 y2
  set x3 : F := lam ^ 2 - x1 - x2
  set y3 : F := lam * (x1 - x3) - y1
  have hlam : lam * (y1 + y2) = x1 ^ 2 + x1 * x2 + x2 ^ 2 + a := div_mul_cancel₀ _ hy
  have hchord : lam * (x2 - x1) = y2 - y1 := by
    have hmul : (y1 + y2) * (lam * (x2 - x1) - (y2 - y1)) = 0 := by
      linear_combination (x2 - x1) * hlam + h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hy)
  change y3 ^ 2 = x3 ^ 3 + a * x3 + b
  exact sub_eq_zero.mp (by
    dsimp only [y3, x3]
    linear_combination h1 + (2 * x1 + x2 - lam ^ 2) * (-hlam - lam * hchord))

/-- **Exact `j = 0` `G_6` CM Automorphism Equivariance of Brier-Joye Unified Addition**:
    on `y^2 = x^3 + b` (`a = 0`), when `ω^2 + ω + 1 = 0`, scaling `x`-coordinates by `ω` scales
    `bjLambda` by `ω^2` and maps `(bjX3, bjY3) ↦ (ω * bjX3, bjY3)`. -/
theorem brier_joye_j0_cm_equivariant {F : Type*} [Field F] (ω x1 y1 x2 y2 : F)
    (hω : ω ^ 2 + ω + 1 = 0) :
    bjLambda 0 (ω * x1) y1 (ω * x2) y2 = ω ^ 2 * bjLambda 0 x1 y1 x2 y2 ∧
    bjX3 0 (ω * x1) y1 (ω * x2) y2 = ω * bjX3 0 x1 y1 x2 y2 ∧
    bjY3 0 (ω * x1) y1 (ω * x2) y2 = bjY3 0 x1 y1 x2 y2 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hω4 : ω ^ 4 = ω := by linear_combination ω * hω3
  have hlam : bjLambda 0 (ω * x1) y1 (ω * x2) y2 = ω ^ 2 * bjLambda 0 x1 y1 x2 y2 := by
    unfold bjLambda
    ring
  have hx3 : bjX3 0 (ω * x1) y1 (ω * x2) y2 = ω * bjX3 0 x1 y1 x2 y2 := by
    unfold bjX3
    rw [hlam]
    linear_combination (bjLambda 0 x1 y1 x2 y2) ^ 2 * hω4
  refine ⟨hlam, hx3, ?_⟩
  unfold bjY3
  rw [hlam, hx3]
  linear_combination bjLambda 0 x1 y1 x2 y2 * (x1 - bjX3 0 x1 y1 x2 y2) * hω3

/-! ## Section 2: Joye (CHES 2007) Right-to-Left Regular Double-Add Constant-Time Ladder -/

/-- Single step of Joye (CHES 2007) right-to-left regular ladder:
    performs EXACTLY ONE double-add `R_{1 - b} ← 2•R_{1 - b} + R_b` on every bit (zero dummy ops!). -/
def joyeStep {G : Type*} [AddCommGroup G] (b : ℕ) (st : G × G) : G × G :=
  if b = 0 then (st.1, 2 • st.2 + st.1) else (2 • st.1 + st.2, st.2)

/-- `m`-bit Joye right-to-left regular ladder processing bits `0, 1, ..., m - 1` of scalar `k`. -/
def joyeLadder {G : Type*} [AddCommGroup G] (P : G) (k : ℕ) : ℕ → G × G
  | 0 => (0, P)
  | j + 1 => joyeStep ((k / 2 ^ j) % 2) (joyeLadder P k j)

/-- **Joye (CHES 2007) Exact Regular-Ladder Loop Invariant**:
    after `j` steps, `R0 = (k % 2^j) • P` and `R1 = (2^j - k % 2^j) • P`. -/
theorem joye_rtl_ladder_invariant {G : Type*} [AddCommGroup G] (P : G) (k : ℕ) :
    ∀ j : ℕ,
      (joyeLadder P k j).1 = (k % 2 ^ j) • P ∧
      (joyeLadder P k j).2 = (2 ^ j - k % 2 ^ j) • P := by
  intro j
  induction j with
  | zero =>
    unfold joyeLadder
    simp [Nat.mod_one]
  | succ j ih =>
    rcases ih with ⟨h0, h1⟩
    unfold joyeLadder joyeStep
    rw [h0, h1]
    have hlt : k % 2 ^ j < 2 ^ j := Nat.mod_lt k (by positivity)
    have hmod_step : k % 2 ^ (j + 1) = k % 2 ^ j + ((k / 2 ^ j) % 2) * 2 ^ j := by
      have hdm1 : 2 ^ j * (k / 2 ^ j) + k % 2 ^ j = k := Nat.div_add_mod k (2 ^ j)
      have hdm2 : 2 * ((k / 2 ^ j) / 2) + (k / 2 ^ j) % 2 = k / 2 ^ j := Nat.div_add_mod (k / 2 ^ j) 2
      have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
      have hb1 : (k / 2 ^ j) % 2 ≤ 1 := by
        have := Nat.mod_lt (k / 2 ^ j) (by omega : 0 < 2)
        omega
      have hmul_le : ((k / 2 ^ j) % 2) * 2 ^ j ≤ 1 * 2 ^ j := Nat.mul_le_mul_right _ hb1
      have hrem_lt : k % 2 ^ j + ((k / 2 ^ j) % 2) * 2 ^ j < 2 ^ (j + 1) := by omega
      have hdecomp : k = 2 ^ (j + 1) * ((k / 2 ^ j) / 2) + (k % 2 ^ j + ((k / 2 ^ j) % 2) * 2 ^ j) := by
        calc k = 2 ^ j * (k / 2 ^ j) + k % 2 ^ j := hdm1.symm
          _ = 2 ^ j * (2 * ((k / 2 ^ j) / 2) + (k / 2 ^ j) % 2) + k % 2 ^ j := by rw [hdm2]
          _ = 2 ^ (j + 1) * ((k / 2 ^ j) / 2) + (k % 2 ^ j + ((k / 2 ^ j) % 2) * 2 ^ j) := by
                rw [hp]; ring
      conv_lhs => rw [hdecomp]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    have hpow2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    by_cases hb : (k / 2 ^ j) % 2 = 0
    · simp only [hb, ↓reduceIte]
      have hkm : k % 2 ^ (j + 1) = k % 2 ^ j := by rw [hmod_step, hb]; simp
      refine ⟨by rw [hkm], ?_⟩
      rw [← mul_nsmul, ← add_nsmul]
      congr 1
      omega
    · have hb1 : (k / 2 ^ j) % 2 = 1 := by
        have := Nat.mod_lt (k / 2 ^ j) (by omega : 0 < 2)
        omega
      simp only [hb, ↓reduceIte]
      have hkm : k % 2 ^ (j + 1) = k % 2 ^ j + 2 ^ j := by rw [hmod_step, hb1]; simp
      refine ⟨?_, ?_⟩
      · rw [← mul_nsmul, ← add_nsmul]
        congr 1
        omega
      · congr 1
        omega

/-- **Joye (CHES 2007) Exact Scalar-Multiplication Correctness & Built-In Fault Checksum**:
    for EVERY `k < 2^m`, `joyeLadder P k m` returns `(k • P, (2^m - k) • P)` and satisfies the
    constant fault-injection checksum `R0 + R1 = (2^m) • P`. -/
theorem joye_rtl_ladder_exact_and_checksum {G : Type*} [AddCommGroup G]
    (P : G) (m k : ℕ) (hk : k < 2 ^ m) :
    (joyeLadder P k m).1 = k • P ∧
    (joyeLadder P k m).1 + (joyeLadder P k m).2 = (2 ^ m) • P := by
  rcases joye_rtl_ladder_invariant P k m with ⟨h0, h1⟩
  rw [Nat.mod_eq_of_lt hk] at h0 h1
  refine ⟨h0, ?_⟩
  rw [h0, h1, ← add_nsmul, Nat.add_sub_of_le (le_of_lt hk)]

/-! ## Section 3: Left-to-Right Constant-Time Regular Ladder with Differential Fault Checksum -/

/-- Left-to-right regular ladder step (one doubling + one addition on EVERY bit):
    `b = 0 => (2•R0, R0 + R1)`, `b = 1 => (R0 + R1, 2•R1)`. -/
def ltrStep {G : Type*} [AddCommGroup G] (b : ℕ) (st : G × G) : G × G :=
  if b = 0 then (2 • st.1, st.1 + st.2) else (st.1 + st.2, 2 • st.2)

/-- `m`-bit left-to-right regular ladder processing scalar `k` from MSB (`m - 1`) down to LSB (`0`). -/
def ltrLadder {G : Type*} [AddCommGroup G] (P : G) : ℕ → ℕ → G × G
  | 0, _ => (0, P)
  | m + 1, k => ltrStep (k % 2) (ltrLadder P m (k / 2))

/-- **Left-to-Right Regular Ladder Exact Invariant & Differential Fault Checksum**:
    for EVERY `m : ℕ` and `k < 2^m`, `ltrLadder P m k` returns `(k • P, (k + 1) • P)` and
    preserves the exact differential fault-detection invariant `R1 - R0 = P`. -/
theorem ltr_regular_ladder_exact {G : Type*} [AddCommGroup G] (P : G) :
    ∀ (m k : ℕ), k < 2 ^ m →
      (ltrLadder P m k).1 = k • P ∧
      (ltrLadder P m k).2 = (k + 1) • P ∧
      (ltrLadder P m k).2 - (ltrLadder P m k).1 = P := by
  intro m
  induction m with
  | zero =>
    intro k hk
    simp only [pow_zero] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    unfold ltrLadder
    simp
  | succ m ih =>
    intro k hk
    have hdiv : k / 2 < 2 ^ m := by rw [pow_succ'] at hk; omega
    rcases ih (k / 2) hdiv with ⟨h0, h1, _⟩
    unfold ltrLadder ltrStep
    rw [h0, h1]
    by_cases hb : k % 2 = 0
    · simp only [hb, ↓reduceIte]
      have hk_eq : 2 * (k / 2) = k := by omega
      have h_fst : 2 • ((k / 2) • P) = k • P := by rw [← mul_nsmul, mul_comm, hk_eq]
      have h_snd : (k / 2) • P + (k / 2 + 1) • P = (k + 1) • P := by
        rw [← add_nsmul]
        congr 1
        omega
      refine ⟨h_fst, h_snd, ?_⟩
      rw [h_fst, h_snd, succ_nsmul, add_sub_cancel_left]
    · simp only [hb, ↓reduceIte]
      have hk_eq : 2 * (k / 2) + 1 = k := by omega
      have h_fst : (k / 2) • P + (k / 2 + 1) • P = k • P := by
        rw [← add_nsmul]
        congr 1
        omega
      have h_snd : 2 • ((k / 2 + 1) • P) = (k + 1) • P := by
        rw [← mul_nsmul]
        congr 1
        omega
      refine ⟨h_fst, h_snd, ?_⟩
      rw [h_fst, h_snd, succ_nsmul, add_sub_cancel_left]

end BrierJoyeRegular
