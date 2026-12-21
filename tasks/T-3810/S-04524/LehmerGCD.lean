import Mathlib.Tactic

/-!
# Lehmer's Matrix Euclidean Reduction Algorithm: Exact Invariants & Soundness (D-03)

Original Lean 4 + Mathlib formalization of the exact `2 × 2` unimodular matrix
invariants powering Lehmer's (1938) multi-precision GCD algorithm (core speedup
for modular inversion in prime-field elliptic-curve arithmetic, `T-0001`):

1. `lehmer_step_det`: each Euclidean matrix step `M_q = [[0, 1], [1, -q]]` has
   determinant `-1`, and composing two steps gives `det = +1` (unimodular!).
2. `lehmer_mul_det`: matrix determinant multiplicativity preserves `|det M| = 1`
   across arbitrary sequences of Lehmer single-precision quotient steps.
3. `lehmer_gcd_preserved`: for ANY `2 × 2` integer matrix `M = [[u0, u1], [v0, v1]]`
   with `det M = u0 * v1 - u1 * v0 = ±1`, applying `M` preserves `Int.gcd` EXACTLY:
   `Int.gcd (u0 * a + u1 * b) (v0 * a + v1 * b) = Int.gcd a b`!
4. `lehmer_step_gcd`: single Euclidean step `(a, b) ↦ (b, a - q * b)` preserves
   `Int.gcd` identically for EVERY `q : ℤ` (not just the exact quotient!).
5. `lehmer_quot_sound`: if the truncated single-precision quotients
   `q_lo = (a_hi) / (b_hi + 1)` and `q_hi = (a_hi + 1) / b_hi` agree on `q`,
   then `q * b ≤ a < (q + 1) * b` for all `a, b` in the leading-word interval!
6. `lehmer_inverse_step`: applying `M_q⁻¹ = [[q, 1], [1, 0]]` recovers `(a, b)`
   identically from `(b, a - q * b)`.
-/

namespace LehmerGCD

/-- 2×2 integer matrix represented as `(u0, u1, v0, v1)`. -/
structure Mat2 where
  u0 : ℤ
  u1 : ℤ
  v0 : ℤ
  v1 : ℤ

def Mat2.det (M : Mat2) : ℤ := M.u0 * M.v1 - M.u1 * M.v0

def Mat2.mul (A B : Mat2) : Mat2 :=
  ⟨A.u0 * B.u0 + A.u1 * B.v0,
   A.u0 * B.u1 + A.u1 * B.v1,
   A.v0 * B.u0 + A.v1 * B.v0,
   A.v0 * B.u1 + A.v1 * B.v1⟩

def Mat2.apply (M : Mat2) (a b : ℤ) : ℤ × ℤ :=
  (M.u0 * a + M.u1 * b, M.v0 * a + M.v1 * b)

def stepMat (q : ℤ) : Mat2 := ⟨0, 1, 1, -q⟩

def invStepMat (q : ℤ) : Mat2 := ⟨q, 1, 1, 0⟩

/-- **1. Unimodularity of single and double Lehmer steps**. -/
theorem lehmer_step_det (q1 q2 : ℤ) :
    (stepMat q1).det = -1 ∧ ((stepMat q2).mul (stepMat q1)).det = 1 := by
  unfold stepMat Mat2.det Mat2.mul
  exact ⟨by ring, by ring⟩

/-- **2. Determinant multiplicativity** (preserves `|det| = 1` over arbitrary chains). -/
theorem lehmer_mul_det (A B : Mat2) :
    (A.mul B).det = A.det * B.det := by
  unfold Mat2.mul Mat2.det; ring

/-- **3. Exact GCD invariance** under any unimodular `2 × 2` integer matrix (`det = ±1`). -/
theorem lehmer_gcd_preserved (M : Mat2) (hdet : M.det = 1 ∨ M.det = -1) (a b : ℤ) :
    Int.gcd (M.apply a b).1 (M.apply a b).2 = Int.gcd a b := by
  unfold Mat2.apply
  set x := M.u0 * a + M.u1 * b
  set y := M.v0 * a + M.v1 * b
  apply Nat.dvd_antisymm
  · have hda : (Int.gcd x y : ℤ) ∣ M.det * a := by
      have heq : M.det * a = M.v1 * x - M.u1 * y := by
        unfold Mat2.det; dsimp only [x, y]; ring
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left x y) M.v1)
                    (dvd_mul_of_dvd_right (Int.gcd_dvd_right x y) M.u1)
    have hdb : (Int.gcd x y : ℤ) ∣ M.det * b := by
      have heq : M.det * b = -M.v0 * x + M.u0 * y := by
        unfold Mat2.det; dsimp only [x, y]; ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left x y) (-M.v0))
                    (dvd_mul_of_dvd_right (Int.gcd_dvd_right x y) M.u0)
    have ha : (Int.gcd x y : ℤ) ∣ a := by
      rcases hdet with h | h <;> rw [h] at hda
      · simpa using hda
      · simpa using hda.neg_right
    have hb : (Int.gcd x y : ℤ) ∣ b := by
      rcases hdet with h | h <;> rw [h] at hdb
      · simpa using hdb
      · simpa using hdb.neg_right
    exact Int.dvd_gcd ha hb
  · have hdx : (Int.gcd a b : ℤ) ∣ x :=
      dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left a b) M.u0)
              (dvd_mul_of_dvd_right (Int.gcd_dvd_right a b) M.u1)
    have hdy : (Int.gcd a b : ℤ) ∣ y :=
      dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left a b) M.v0)
              (dvd_mul_of_dvd_right (Int.gcd_dvd_right a b) M.v1)
    exact Int.dvd_gcd hdx hdy

/-- **4. Single Euclidean step preserves `Int.gcd`** for every integer `q`. -/
theorem lehmer_step_gcd (a b q : ℤ) :
    Int.gcd b (a - q * b) = Int.gcd a b := by
  have h := lehmer_gcd_preserved (stepMat q) (Or.inr (lehmer_step_det q q).1) a b
  have h1 : (stepMat q).apply a b = (b, a - q * b) := by
    unfold stepMat Mat2.apply
    exact Prod.ext (by ring) (by ring)
  simpa [h1] using h

/-- **5. Leading-word quotient soundness**: if `q` brackets the leading-word
interval `[a_hi/(b_hi+1), (a_hi+1)/b_hi]`, then `q * b ≤ a < (q + 1) * b`. -/
theorem lehmer_quot_sound {a b a_hi b_hi W q : ℤ}
    (hW : 0 < W) (hb_hi : 0 < b_hi) (ha_hi_nn : 0 ≤ a_hi)
    (ha_lo : a_hi * W ≤ a) (ha_hi : a < (a_hi + 1) * W)
    (hb_lo : b_hi * W ≤ b) (hb_hi' : b < (b_hi + 1) * W)
    (hq_lo : q * (b_hi + 1) ≤ a_hi) (hq_hi : a_hi + 1 ≤ (q + 1) * b_hi) :
    q * b ≤ a ∧ a < (q + 1) * b := by
  have hq_nn : 0 ≤ q ∨ q < 0 := le_or_gt 0 q
  have hb_pos : 0 < b := by nlinarith
  constructor
  · rcases hq_nn with hnn | hneg
    · calc q * b ≤ q * ((b_hi + 1) * W) := mul_le_mul_of_nonneg_left (le_of_lt hb_hi') hnn
        _ = q * (b_hi + 1) * W := by ring
        _ ≤ a_hi * W := mul_le_mul_of_nonneg_right hq_lo (le_of_lt hW)
        _ ≤ a := ha_lo
    · have : q * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) (le_of_lt hb_pos)
      have ha0 : 0 ≤ a := by nlinarith
      linarith
  · have hq1_nn : 0 ≤ q + 1 := by nlinarith
    calc a < (a_hi + 1) * W := ha_hi
      _ ≤ (q + 1) * b_hi * W := mul_le_mul_of_nonneg_right hq_hi (le_of_lt hW)
      _ = (q + 1) * (b_hi * W) := by ring
      _ ≤ (q + 1) * b := mul_le_mul_of_nonneg_left hb_lo hq1_nn

/-- **6. Exact inverse step**: `invStepMat q * stepMat q = I`. -/
theorem lehmer_inverse_step (q a b : ℤ) :
    (invStepMat q).apply (stepMat q |>.apply a b).1 (stepMat q |>.apply a b).2 = (a, b) := by
  unfold invStepMat stepMat Mat2.apply
  exact Prod.ext (by ring) (by ring)

end LehmerGCD
