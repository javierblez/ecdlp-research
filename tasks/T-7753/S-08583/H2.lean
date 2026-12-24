import Mathlib

open Polynomial

namespace ECDLP.R901J0

/-- The exponent of `x` left over when an `x`-only `j = 0` division polynomial
is compressed in `u = x^3`: `1` for multiples of `3`, `0` otherwise. -/
def delta3 (n : ℕ) : ℕ := if n % 3 = 0 then 1 else 0

/-- Pure-`u` compressed `j = 0` division polynomial recurrence `G_n(u)` with
`u = x^3` over `ℚ`. -/
noncomputable def divPolyG (b : ℚ) : ℕ → ℚ[X]
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => C 3 * (X + C (4 * b))
  | 4 => C 2 * (X ^ 2 + C (20 * b) * X + C (-8 * b ^ 2))
  | N + 5 =>
      let m := (N + 5) / 2
      if (N + 5) % 2 = 1 then
        if m % 2 = 0 then
          C 16 * (X + C b) ^ 2 * X ^ (delta3 m) * divPolyG b (m + 2) *
              (divPolyG b m) ^ 3 -
            X ^ (delta3 (m + 1)) * divPolyG b (m - 1) *
              (divPolyG b (m + 1)) ^ 3
        else
          X ^ (delta3 m) * divPolyG b (m + 2) * (divPolyG b m) ^ 3 -
            C 16 * (X + C b) ^ 2 * X ^ (delta3 (m + 1)) *
              divPolyG b (m - 1) * (divPolyG b (m + 1)) ^ 3
      else
        divPolyG b m * (X ^ (delta3 (m + 2)) * divPolyG b (m + 2) *
            (divPolyG b (m - 1)) ^ 2 -
          X ^ (delta3 (m + 1)) * divPolyG b (m - 2) *
            (divPolyG b (m + 1)) ^ 2)
termination_by n => n
decreasing_by all_goals omega

/-- Exact degree of the full `x`-polynomial `f_n(x) = x^(delta3 n) G_n(x^3)`. -/
def targetDegX (n : ℕ) : ℕ :=
  if n % 2 = 1 then (n ^ 2 - 1) / 2 else (n ^ 2 - 4) / 2

/-- Exact degree of `G_n(u)` in `u`. -/
def targetDegU (n : ℕ) : ℕ :=
  n ^ 2 / 6 - if n % 6 = 0 then 1 else 0

/-- Exact leading coefficient of `G_n(u)`: `n` for odd `n` and `n/2` for even `n`. -/
noncomputable def targetLC (n : ℕ) : ℚ :=
  if n % 2 = 1 then (n : ℚ) else (n : ℚ) / 2

/-- Bundled exact degree and leading-coefficient data for a polynomial. -/
def HasDegLC (p : ℚ[X]) (d : ℕ) (c : ℚ) : Prop :=
  p ≠ 0 ∧ p.natDegree = d ∧ p.leadingCoeff = c

section DegreeArithmetic

lemma targetDegU_6q_0 (q : ℕ) : targetDegU (6*q) = 6*q^2 - 1 := by
  unfold targetDegU
  have hmod : (6*q) % 6 = 0 := by omega
  simp [hmod]
  have hsq : (6*q)^2 = 36*q^2 := by ring
  rw [hsq]
  set Q : ℕ := q^2
  omega

lemma targetDegU_6q_1 (q : ℕ) : targetDegU (6*q+1) = 6*q^2 + 2*q := by
  unfold targetDegU
  have hmod : (6*q+1) % 6 = 1 := by omega
  simp [hmod]
  have hsq : (6*q+1)^2 = 36*q^2 + 12*q + 1 := by ring
  rw [hsq]
  set Q : ℕ := q^2
  omega

lemma targetDegU_6q_2 (q : ℕ) : targetDegU (6*q+2) = 6*q^2 + 4*q := by
  unfold targetDegU
  have hmod : (6*q+2) % 6 = 2 := by omega
  simp [hmod]
  have hsq : (6*q+2)^2 = 36*q^2 + 24*q + 4 := by ring
  rw [hsq]
  set Q : ℕ := q^2
  omega

lemma targetDegU_6q_3 (q : ℕ) : targetDegU (6*q+3) = 6*q^2 + 6*q + 1 := by
  unfold targetDegU
  have hmod : (6*q+3) % 6 = 3 := by omega
  simp [hmod]
  have hsq : (6*q+3)^2 = 36*q^2 + 36*q + 9 := by ring
  rw [hsq]
  set Q : ℕ := q^2
  omega

lemma targetDegU_6q_4 (q : ℕ) : targetDegU (6*q+4) = 6*q^2 + 8*q + 2 := by
  unfold targetDegU
  have hmod : (6*q+4) % 6 = 4 := by omega
  simp [hmod]
  have hsq : (6*q+4)^2 = 36*q^2 + 48*q + 16 := by ring
  rw [hsq]
  set Q : ℕ := q^2
  omega

lemma targetDegU_6q_5 (q : ℕ) : targetDegU (6*q+5) = 6*q^2 + 10*q + 4 := by
  unfold targetDegU
  have hmod : (6*q+5) % 6 = 5 := by omega
  simp [hmod]
  have hsq : (6*q+5)^2 = 36*q^2 + 60*q + 25 := by ring
  rw [hsq]
  set Q : ℕ := q^2
  omega

lemma targetDegU_6q_sub1 (q : ℕ) : targetDegU (6*q - 1) = 6*q^2 - 2*q := by
  by_cases hq : q = 0
  · subst q; norm_num [targetDegU]
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have harg : 6*(q'+1)-1 = 6*q'+5 := by omega
    rw [harg, targetDegU_6q_5]
    have h : (q'+1)^2 = q'^2 + 2*q' + 1 := by ring
    rw [h]
    omega

lemma targetDegU_6q_sub2 (q : ℕ) : targetDegU (6*q - 2) = 6*q^2 - 4*q := by
  by_cases hq : q = 0
  · subst q; norm_num [targetDegU]
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have harg : 6*(q'+1)-2 = 6*q'+4 := by omega
    rw [harg]
    unfold targetDegU
    have hmod : (6*q'+4) % 6 = 4 := by omega
    simp [hmod]
    have hsq : (6*q'+4)^2 = 36*q'^2 + 48*q' + 16 := by ring
    rw [hsq]
    have h : (q'+1)^2 = q'^2 + 2*q' + 1 := by ring
    rw [h]
    set Q : ℕ := q'^2
    omega

lemma delta3_6q_0 (q : ℕ) : delta3 (6*q) = 1 := by
  unfold delta3
  simp [show (6*q) % 3 = 0 by omega]

lemma delta3_6q_1 (q : ℕ) : delta3 (6*q+1) = 0 := by
  unfold delta3
  simp [show (6*q+1) % 3 ≠ 0 by omega]

lemma delta3_6q_2 (q : ℕ) : delta3 (6*q+2) = 0 := by
  unfold delta3
  simp [show (6*q+2) % 3 ≠ 0 by omega]

lemma delta3_6q_3 (q : ℕ) : delta3 (6*q+3) = 1 := by
  unfold delta3
  simp [show (6*q+3) % 3 = 0 by omega]

lemma delta3_6q_4 (q : ℕ) : delta3 (6*q+4) = 0 := by
  unfold delta3
  simp [show (6*q+4) % 3 ≠ 0 by omega]

lemma delta3_6q_5 (q : ℕ) : delta3 (6*q+5) = 0 := by
  unfold delta3
  simp [show (6*q+5) % 3 ≠ 0 by omega]

section RecurrenceArith

lemma arith_odd_even_0 (q : ℕ) (hq : 1 ≤ q) :
    (targetDegU (2*(6*q)+1) = 2 + delta3 (6*q) + targetDegU (6*q+2) +
        3 * targetDegU (6*q)) ∧
      (targetDegU (2*(6*q)+1) = delta3 (6*q+1) + targetDegU (6*q-1) +
        3 * targetDegU (6*q+1)) := by
  constructor
  · rw [show 2*(6*q)+1 = 6*(2*q)+1 by ring, targetDegU_6q_1,
      delta3_6q_0, targetDegU_6q_2, targetDegU_6q_0]
    ring_nf
    set Q : ℕ := q^2
    have hQ1 : 1 ≤ Q := by rw [show Q = q^2 from rfl]; exact one_le_pow₀ hq
    have hqQ : q ≤ Q := by
      rw [show Q = q^2 from rfl]; exact Nat.le_self_pow (n := 2) (by norm_num) q
    omega
  · rw [show 2*(6*q)+1 = 6*(2*q)+1 by ring, targetDegU_6q_1,
      delta3_6q_1, targetDegU_6q_sub1 q, targetDegU_6q_1]
    ring_nf
    set Q : ℕ := q^2
    have hQ1 : 1 ≤ Q := by rw [show Q = q^2 from rfl]; exact one_le_pow₀ hq
    have hqQ : q ≤ Q := by
      rw [show Q = q^2 from rfl]; exact Nat.le_self_pow (n := 2) (by norm_num) q
    omega

lemma arith_odd_even_2 (q : ℕ) :
    (targetDegU (2*(6*q+2)+1) = 2 + delta3 (6*q+2) +
        targetDegU (6*q+4) + 3 * targetDegU (6*q+2)) ∧
      (targetDegU (2*(6*q+2)+1) = delta3 (6*q+3) +
        targetDegU (6*q+1) + 3 * targetDegU (6*q+3)) := by
  constructor
  · rw [show 2*(6*q+2)+1 = 6*(2*q)+5 by ring, targetDegU_6q_5,
      delta3_6q_2, targetDegU_6q_4, targetDegU_6q_2]
    ring_nf
  · rw [show 2*(6*q+2)+1 = 6*(2*q)+5 by ring, targetDegU_6q_5,
      delta3_6q_3, targetDegU_6q_1, targetDegU_6q_3]
    ring_nf

lemma arith_odd_even_4 (q : ℕ) (hq : 1 ≤ q) :
    (targetDegU (2*(6*q+4)+1) = 2 + delta3 (6*q+4) +
        targetDegU (6*q+6) + 3 * targetDegU (6*q+4)) ∧
      (targetDegU (2*(6*q+4)+1) = delta3 (6*q+5) +
        targetDegU (6*q+3) + 3 * targetDegU (6*q+5)) := by
  constructor
  · rw [show 2*(6*q+4)+1 = 6*(2*q+1)+3 by ring, targetDegU_6q_3,
      delta3_6q_4, show 6*q+6 = 6*(q+1) by ring, targetDegU_6q_0 (q+1),
      targetDegU_6q_4]
    ring_nf
    set Q : ℕ := q^2
    have hQ1 : 1 ≤ Q := by rw [show Q = q^2 from rfl]; exact one_le_pow₀ hq
    have hqQ : q ≤ Q := by
      rw [show Q = q^2 from rfl]; exact Nat.le_self_pow (n := 2) (by norm_num) q
    omega
  · rw [show 2*(6*q+4)+1 = 6*(2*q+1)+3 by ring, targetDegU_6q_3,
      delta3_6q_5, targetDegU_6q_3, targetDegU_6q_5]
    ring_nf

lemma arith_odd_odd_1 (q : ℕ) (hq : 1 ≤ q) :
    (targetDegU (2*(6*q+1)+1) = delta3 (6*q+1) +
        targetDegU (6*q+3) + 3 * targetDegU (6*q+1)) ∧
      (targetDegU (2*(6*q+1)+1) = 2 + delta3 (6*q+2) +
        targetDegU (6*q) + 3 * targetDegU (6*q+2)) := by
  constructor
  · rw [show 2*(6*q+1)+1 = 6*(2*q)+3 by ring, targetDegU_6q_3,
      delta3_6q_1, targetDegU_6q_3, targetDegU_6q_1]
    ring_nf
  · rw [show 2*(6*q+1)+1 = 6*(2*q)+3 by ring, targetDegU_6q_3,
      delta3_6q_2, targetDegU_6q_0, targetDegU_6q_2]
    ring_nf
    set Q : ℕ := q^2
    have hQ1 : 1 ≤ Q := by rw [show Q = q^2 from rfl]; exact one_le_pow₀ hq
    have hqQ : q ≤ Q := by
      rw [show Q = q^2 from rfl]; exact Nat.le_self_pow (n := 2) (by norm_num) q
    omega

lemma arith_odd_odd_3 (q : ℕ) :
    (targetDegU (2*(6*q+3)+1) = delta3 (6*q+3) +
        targetDegU (6*q+5) + 3 * targetDegU (6*q+3)) ∧
      (targetDegU (2*(6*q+3)+1) = 2 + delta3 (6*q+4) +
        targetDegU (6*q+2) + 3 * targetDegU (6*q+4)) := by
  constructor
  · rw [show 2*(6*q+3)+1 = 6*(2*q+1)+1 by ring, targetDegU_6q_1,
      delta3_6q_3, targetDegU_6q_5, targetDegU_6q_3]
    ring_nf
  · rw [show 2*(6*q+3)+1 = 6*(2*q+1)+1 by ring, targetDegU_6q_1,
      delta3_6q_4, targetDegU_6q_2, targetDegU_6q_4]
    ring_nf

lemma arith_odd_odd_5 (q : ℕ) (hq : 1 ≤ q) :
    (targetDegU (2*(6*q+5)+1) = delta3 (6*q+5) +
        targetDegU (6*q+7) + 3 * targetDegU (6*q+5)) ∧
      (targetDegU (2*(6*q+5)+1) = 2 + delta3 (6*q+6) +
        targetDegU (6*q+4) + 3 * targetDegU (6*q+6)) := by
  constructor
  · rw [show 2*(6*q+5)+1 = 6*(2*q+1)+5 by ring, targetDegU_6q_5,
      delta3_6q_5, show 6*q+7 = 6*(q+1)+1 by ring, targetDegU_6q_1 (q+1),
      targetDegU_6q_5]
    ring_nf
  · rw [show 2*(6*q+5)+1 = 6*(2*q+1)+5 by ring, targetDegU_6q_5,
      show 6*q+6 = 6*(q+1) by ring, delta3_6q_0 (q+1),
      targetDegU_6q_4, targetDegU_6q_0 (q+1)]
    ring_nf
    set Q : ℕ := q^2
    have hQ1 : 1 ≤ Q := by rw [show Q = q^2 from rfl]; exact one_le_pow₀ hq
    have hqQ : q ≤ Q := by
      rw [show Q = q^2 from rfl]; exact Nat.le_self_pow (n := 2) (by norm_num) q
    omega

lemma arith_even_0 (q : ℕ) (hq : 1 ≤ q) :
    (targetDegU (2*(6*q)) = targetDegU (6*q) + delta3 (6*q+2) +
        targetDegU (6*q+2) + 2 * targetDegU (6*q - 1)) ∧
      (targetDegU (2*(6*q)) = targetDegU (6*q) + delta3 (6*q+1) +
        targetDegU (6*q - 2) + 2 * targetDegU (6*q+1)) := by
  constructor
  · rw [show 2*(6*q) = 6*(2*q) by ring, targetDegU_6q_0, targetDegU_6q_0,
      delta3_6q_2, targetDegU_6q_2, targetDegU_6q_sub1 q]
    ring_nf
    set Q : ℕ := q^2
    have hQ1 : 1 ≤ Q := by rw [show Q = q^2 from rfl]; exact one_le_pow₀ hq
    have hqQ : q ≤ Q := by
      rw [show Q = q^2 from rfl]; exact Nat.le_self_pow (n := 2) (by norm_num) q
    omega
  · rw [show 2*(6*q) = 6*(2*q) by ring, targetDegU_6q_0, targetDegU_6q_0,
      delta3_6q_1, targetDegU_6q_sub2 q, targetDegU_6q_1]
    ring_nf
    set Q : ℕ := q^2
    have hQ1 : 1 ≤ Q := by rw [show Q = q^2 from rfl]; exact one_le_pow₀ hq
    have hqQ : q ≤ Q := by
      rw [show Q = q^2 from rfl]; exact Nat.le_self_pow (n := 2) (by norm_num) q
    omega

lemma arith_even_1 (q : ℕ) (hq : 1 ≤ q) :
    (targetDegU (2*(6*q+1)) = targetDegU (6*q+1) + delta3 (6*q+3) +
        targetDegU (6*q+3) + 2 * targetDegU (6*q)) ∧
      (targetDegU (2*(6*q+1)) = targetDegU (6*q+1) + delta3 (6*q+2) +
        targetDegU (6*q - 1) + 2 * targetDegU (6*q+2)) := by
  constructor
  · rw [show 2*(6*q+1) = 6*(2*q)+2 by ring, targetDegU_6q_2,
      targetDegU_6q_1, delta3_6q_3, targetDegU_6q_3, targetDegU_6q_0]
    ring_nf
    set Q : ℕ := q^2
    have hQ1 : 1 ≤ Q := by rw [show Q = q^2 from rfl]; exact one_le_pow₀ hq
    have hqQ : q ≤ Q := by
      rw [show Q = q^2 from rfl]; exact Nat.le_self_pow (n := 2) (by norm_num) q
    omega
  · rw [show 2*(6*q+1) = 6*(2*q)+2 by ring, targetDegU_6q_2,
      targetDegU_6q_1, delta3_6q_2, targetDegU_6q_sub1 q, targetDegU_6q_2]
    ring_nf
    set Q : ℕ := q^2
    have hQ1 : 1 ≤ Q := by rw [show Q = q^2 from rfl]; exact one_le_pow₀ hq
    have hqQ : q ≤ Q := by
      rw [show Q = q^2 from rfl]; exact Nat.le_self_pow (n := 2) (by norm_num) q
    omega

lemma arith_even_2 (q : ℕ) (hq : 1 ≤ q) :
    (targetDegU (2*(6*q+2)) = targetDegU (6*q+2) + delta3 (6*q+4) +
        targetDegU (6*q+4) + 2 * targetDegU (6*q+1)) ∧
      (targetDegU (2*(6*q+2)) = targetDegU (6*q+2) + delta3 (6*q+3) +
        targetDegU (6*q) + 2 * targetDegU (6*q+3)) := by
  constructor
  · rw [show 2*(6*q+2) = 6*(2*q)+4 by ring, targetDegU_6q_4,
      targetDegU_6q_2, delta3_6q_4, targetDegU_6q_4, targetDegU_6q_1]
    ring_nf
  · rw [show 2*(6*q+2) = 6*(2*q)+4 by ring, targetDegU_6q_4,
      targetDegU_6q_2, delta3_6q_3, targetDegU_6q_0, targetDegU_6q_3]
    ring_nf
    set Q : ℕ := q^2
    have hQ1 : 1 ≤ Q := by rw [show Q = q^2 from rfl]; exact one_le_pow₀ hq
    have hqQ : q ≤ Q := by
      rw [show Q = q^2 from rfl]; exact Nat.le_self_pow (n := 2) (by norm_num) q
    omega

lemma arith_even_3 (q : ℕ) :
    (targetDegU (2*(6*q+3)) = targetDegU (6*q+3) + delta3 (6*q+5) +
        targetDegU (6*q+5) + 2 * targetDegU (6*q+2)) ∧
      (targetDegU (2*(6*q+3)) = targetDegU (6*q+3) + delta3 (6*q+4) +
        targetDegU (6*q+1) + 2 * targetDegU (6*q+4)) := by
  constructor
  · rw [show 2*(6*q+3) = 6*(2*q+1) by ring, targetDegU_6q_0 (2*q+1),
      targetDegU_6q_3, delta3_6q_5, targetDegU_6q_5, targetDegU_6q_2]
    ring_nf
    omega
  · rw [show 2*(6*q+3) = 6*(2*q+1) by ring, targetDegU_6q_0 (2*q+1),
      targetDegU_6q_3, delta3_6q_4, targetDegU_6q_1, targetDegU_6q_4]
    ring_nf
    omega

lemma arith_even_4 (q : ℕ) (hq : 1 ≤ q) :
    (targetDegU (2*(6*q+4)) = targetDegU (6*q+4) + delta3 (6*q+6) +
        targetDegU (6*q+6) + 2 * targetDegU (6*q+3)) ∧
      (targetDegU (2*(6*q+4)) = targetDegU (6*q+4) + delta3 (6*q+5) +
        targetDegU (6*q+2) + 2 * targetDegU (6*q+5)) := by
  constructor
  · rw [show 2*(6*q+4) = 6*(2*q+1)+2 by ring, targetDegU_6q_2 (2*q+1),
      targetDegU_6q_4, show 6*q+6 = 6*(q+1) by ring,
      delta3_6q_0 (q+1), targetDegU_6q_0 (q+1), targetDegU_6q_3]
    ring_nf
    set Q : ℕ := q^2
    have hQ1 : 1 ≤ Q := by rw [show Q = q^2 from rfl]; exact one_le_pow₀ hq
    have hqQ : q ≤ Q := by
      rw [show Q = q^2 from rfl]; exact Nat.le_self_pow (n := 2) (by norm_num) q
    omega
  · rw [show 2*(6*q+4) = 6*(2*q+1)+2 by ring, targetDegU_6q_2 (2*q+1),
      targetDegU_6q_4, delta3_6q_5, targetDegU_6q_2, targetDegU_6q_5]
    ring_nf

lemma arith_even_5 (q : ℕ) (hq : 1 ≤ q) :
    (targetDegU (2*(6*q+5)) = targetDegU (6*q+5) + delta3 (6*q+7) +
        targetDegU (6*q+7) + 2 * targetDegU (6*q+4)) ∧
      (targetDegU (2*(6*q+5)) = targetDegU (6*q+5) + delta3 (6*q+6) +
        targetDegU (6*q+3) + 2 * targetDegU (6*q+6)) := by
  constructor
  · rw [show 2*(6*q+5) = 6*(2*q+1)+4 by ring, targetDegU_6q_4 (2*q+1),
      targetDegU_6q_5, show 6*q+7 = 6*(q+1)+1 by ring,
      delta3_6q_1 (q+1), targetDegU_6q_1 (q+1), targetDegU_6q_4]
    ring_nf
  · rw [show 2*(6*q+5) = 6*(2*q+1)+4 by ring, targetDegU_6q_4 (2*q+1),
      targetDegU_6q_5, show 6*q+6 = 6*(q+1) by ring,
      delta3_6q_0 (q+1), targetDegU_6q_3, targetDegU_6q_0 (q+1)]
    ring_nf
    set Q : ℕ := q^2
    have hQ1 : 1 ≤ Q := by rw [show Q = q^2 from rfl]; exact one_le_pow₀ hq
    have hqQ : q ≤ Q := by
      rw [show Q = q^2 from rfl]; exact Nat.le_self_pow (n := 2) (by norm_num) q
    omega

lemma arith_odd_even_all (m : ℕ) (hm2 : 2 ≤ m) (hpar : m % 2 = 0) :
    (targetDegU (2*m+1) = 2 + delta3 m + targetDegU (m+2) +
        3 * targetDegU m) ∧
      (targetDegU (2*m+1) = delta3 (m+1) + targetDegU (m-1) +
        3 * targetDegU (m+1)) := by
  have hmod6 : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h6 : m % 6
  · have hq : 1 ≤ m/6 := by omega
    have hmq : m = 6*(m/6) := by omega
    rw [hmq]
    exact arith_odd_even_0 (m/6) hq
  · omega
  · have hmq : m = 6*(m/6)+2 := by omega
    rw [hmq]
    exact arith_odd_even_2 (m/6)
  · omega
  · by_cases hq0 : m/6 = 0
    · have hm4 : m = 4 := by omega
      rw [hm4]
      constructor <;> norm_num [targetDegU, delta3]
    · have hq : 1 ≤ m/6 := by omega
      have hmq : m = 6*(m/6)+4 := by omega
      rw [hmq]
      exact arith_odd_even_4 (m/6) hq
  · omega

lemma arith_odd_odd_all (m : ℕ) (hm2 : 2 ≤ m) (hpar : m % 2 = 1) :
    (targetDegU (2*m+1) = delta3 m + targetDegU (m+2) +
        3 * targetDegU m) ∧
      (targetDegU (2*m+1) = 2 + delta3 (m+1) + targetDegU (m-1) +
        3 * targetDegU (m+1)) := by
  have hmod6 : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h6 : m % 6
  · omega
  · have hq : 1 ≤ m/6 := by omega
    have hmq : m = 6*(m/6)+1 := by omega
    rw [hmq]
    exact arith_odd_odd_1 (m/6) hq
  · omega
  · have hmq : m = 6*(m/6)+3 := by omega
    rw [hmq]
    exact arith_odd_odd_3 (m/6)
  · omega
  · by_cases hq0 : m/6 = 0
    · have hm5 : m = 5 := by omega
      rw [hm5]
      constructor <;> norm_num [targetDegU, delta3]
    · have hq : 1 ≤ m/6 := by omega
      have hmq : m = 6*(m/6)+5 := by omega
      rw [hmq]
      exact arith_odd_odd_5 (m/6) hq

lemma arith_even_all (m : ℕ) (hm3 : 3 ≤ m) :
    (targetDegU (2*m) = targetDegU m + delta3 (m+2) +
        targetDegU (m+2) + 2 * targetDegU (m-1)) ∧
      (targetDegU (2*m) = targetDegU m + delta3 (m+1) +
        targetDegU (m-2) + 2 * targetDegU (m+1)) := by
  have hmod6 : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h6 : m % 6
  · have hq : 1 ≤ m/6 := by omega
    have hmq : m = 6*(m/6) := by omega
    rw [hmq]
    exact arith_even_0 (m/6) hq
  · have hq : 1 ≤ m/6 := by omega
    have hmq : m = 6*(m/6)+1 := by omega
    rw [hmq]
    exact arith_even_1 (m/6) hq
  · have hq : 1 ≤ m/6 := by omega
    have hmq : m = 6*(m/6)+2 := by omega
    rw [hmq]
    exact arith_even_2 (m/6) hq
  · have hmq : m = 6*(m/6)+3 := by omega
    rw [hmq]
    exact arith_even_3 (m/6)
  · by_cases hq0 : m/6 = 0
    · have hm4 : m = 4 := by omega
      rw [hm4]
      constructor <;> norm_num [targetDegU, delta3]
    · have hq : 1 ≤ m/6 := by omega
      have hmq : m = 6*(m/6)+4 := by omega
      rw [hmq]
      exact arith_even_4 (m/6) hq
  · by_cases hq0 : m/6 = 0
    · have hm5 : m = 5 := by omega
      rw [hm5]
      constructor <;> norm_num [targetDegU, delta3]
    · have hq : 1 ≤ m/6 := by omega
      have hmq : m = 6*(m/6)+5 := by omega
      rw [hmq]
      exact arith_even_5 (m/6) hq

end RecurrenceArith

lemma targetDegX_relation (n : ℕ) (hn : 1 ≤ n) :
    3 * targetDegU n + delta3 n = targetDegX n := by
  have hmod6 : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h6 : n % 6
  · set q := n / 6
    have hq : 1 ≤ q := by omega
    have hnq : n = 6*q := by omega
    rw [hnq, targetDegU_6q_0, delta3_6q_0]
    unfold targetDegX
    have hpar : (6*q) % 2 = 0 := by omega
    simp [hpar]
    ring_nf
    set Q : ℕ := q^2
    have hQ1 : 1 ≤ Q := by
      rw [show Q = q^2 from rfl]; exact one_le_pow₀ hq
    have hqQ : q ≤ Q := by
      rw [show Q = q^2 from rfl]; exact Nat.le_self_pow (n := 2) (by norm_num) q
    omega
  · set q := n / 6
    have hnq : n = 6*q+1 := by omega
    rw [hnq, targetDegU_6q_1, delta3_6q_1]
    unfold targetDegX
    have hpar : (6*q+1) % 2 = 1 := by omega
    simp [hpar]
    ring_nf
    set Q : ℕ := q^2
    omega
  · set q := n / 6
    have hnq : n = 6*q+2 := by omega
    rw [hnq, targetDegU_6q_2, delta3_6q_2]
    unfold targetDegX
    have hpar : (6*q+2) % 2 = 0 := by omega
    simp [hpar]
    ring_nf
    set Q : ℕ := q^2
    omega
  · set q := n / 6
    have hnq : n = 6*q+3 := by omega
    rw [hnq, targetDegU_6q_3, delta3_6q_3]
    unfold targetDegX
    have hpar : (6*q+3) % 2 = 1 := by omega
    simp [hpar]
    ring_nf
    set Q : ℕ := q^2
    omega
  · set q := n / 6
    have hnq : n = 6*q+4 := by omega
    rw [hnq, targetDegU_6q_4, delta3_6q_4]
    unfold targetDegX
    have hpar : (6*q+4) % 2 = 0 := by omega
    simp [hpar]
    ring_nf
    set Q : ℕ := q^2
    omega
  · set q := n / 6
    have hnq : n = 6*q+5 := by omega
    rw [hnq, targetDegU_6q_5, delta3_6q_5]
    unfold targetDegX
    have hpar : (6*q+5) % 2 = 1 := by omega
    simp [hpar]
    ring_nf
    set Q : ℕ := q^2
    omega

lemma targetDegU_barrier (n : ℕ) (hn : 1 ≤ n) :
    n ^ 2 ≤ 6 * targetDegU n + 6 := by
  have hmod6 : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h6 : n % 6
  · set q := n / 6
    have hq : 1 ≤ q := by omega
    have hnq : n = 6*q := by omega
    rw [hnq, targetDegU_6q_0]
    have hsq : (6*q)^2 = 36*q^2 := by ring
    rw [hsq]
    set Q : ℕ := q^2
    have hQ1 : 1 ≤ Q := by
      rw [show Q = q^2 from rfl]; exact one_le_pow₀ hq
    have hqQ : q ≤ Q := by
      rw [show Q = q^2 from rfl]; exact Nat.le_self_pow (n := 2) (by norm_num) q
    omega
  · set q := n / 6
    have hnq : n = 6*q+1 := by omega
    rw [hnq, targetDegU_6q_1]
    have hsq : (6*q+1)^2 = 36*q^2 + 12*q + 1 := by ring
    rw [hsq]
    set Q : ℕ := q^2
    omega
  · set q := n / 6
    have hnq : n = 6*q+2 := by omega
    rw [hnq, targetDegU_6q_2]
    have hsq : (6*q+2)^2 = 36*q^2 + 24*q + 4 := by ring
    rw [hsq]
    set Q : ℕ := q^2
    omega
  · set q := n / 6
    have hnq : n = 6*q+3 := by omega
    rw [hnq, targetDegU_6q_3]
    have hsq : (6*q+3)^2 = 36*q^2 + 36*q + 9 := by ring
    rw [hsq]
    set Q : ℕ := q^2
    omega
  · set q := n / 6
    have hnq : n = 6*q+4 := by omega
    rw [hnq, targetDegU_6q_4]
    have hsq : (6*q+4)^2 = 36*q^2 + 48*q + 16 := by ring
    rw [hsq]
    set Q : ℕ := q^2
    omega
  · set q := n / 6
    have hnq : n = 6*q+5 := by omega
    rw [hnq, targetDegU_6q_5]
    have hsq : (6*q+5)^2 = 36*q^2 + 60*q + 25 := by ring
    rw [hsq]
    set Q : ℕ := q^2
    omega

end DegreeArithmetic

section DegreeLC

lemma hasDegLC_one : HasDegLC (1 : ℚ[X]) 0 1 := by
  refine ⟨one_ne_zero, ?_, ?_⟩ <;> simp

lemma hasDegLC_X_add_C (b : ℚ) : HasDegLC (X + C b : ℚ[X]) 1 1 := by
  refine ⟨X_add_C_ne_zero b, natDegree_X_add_C b, leadingCoeff_X_add_C b⟩

lemma hasDegLC_X_add_C_sq (b : ℚ) :
    HasDegLC ((X + C b) ^ 2 : ℚ[X]) 2 1 := by
  refine ⟨pow_ne_zero 2 (X_add_C_ne_zero b), ?_, ?_⟩
  · rw [natDegree_pow, natDegree_X_add_C]
  · simp [leadingCoeff_pow, leadingCoeff_X_add_C]

lemma hasDegLC_quadratic (b : ℚ) :
    HasDegLC (X ^ 2 + C (20 * b) * X + C (-8 * b ^ 2) : ℚ[X]) 2 1 := by
  have hpoly : (X ^ 2 + C (20 * b) * X + C (-8 * b ^ 2) : ℚ[X]) =
      C (1 : ℚ) * X ^ 2 + C (20 * b) * X + C (-8 * b ^ 2) := by simp
  have hdeg : (X ^ 2 + C (20 * b) * X + C (-8 * b ^ 2) : ℚ[X]).natDegree = 2 := by
    rw [hpoly]
    exact Polynomial.natDegree_quadratic (a := (1 : ℚ)) (b := 20 * b)
      (c := -8 * b ^ 2) one_ne_zero
  have hlc : (X ^ 2 + C (20 * b) * X + C (-8 * b ^ 2) : ℚ[X]).leadingCoeff = 1 := by
    rw [hpoly]
    exact Polynomial.leadingCoeff_quadratic (a := (1 : ℚ)) (b := 20 * b)
      (c := -8 * b ^ 2) one_ne_zero
  refine ⟨?_, hdeg, hlc⟩
  intro hzero
  rw [hzero] at hdeg
  simp at hdeg

lemma hasDegLC_C_mul {p : ℚ[X]} {d : ℕ} {c a : ℚ} (ha : a ≠ 0)
    (hp : HasDegLC p d c) : HasDegLC (C a * p) d (a * c) := by
  refine ⟨mul_ne_zero (C_ne_zero.mpr ha) hp.1, ?_, ?_⟩
  · rw [natDegree_C_mul ha, hp.2.1]
  · rw [leadingCoeff_mul, leadingCoeff_C, hp.2.2]

lemma hasDegLC_mul {p q : ℚ[X]} {d1 d2 : ℕ} {c1 c2 : ℚ}
    (hp : HasDegLC p d1 c1) (hq : HasDegLC q d2 c2) :
    HasDegLC (p * q) (d1 + d2) (c1 * c2) := by
  refine ⟨mul_ne_zero hp.1 hq.1, ?_, ?_⟩
  · rw [natDegree_mul hp.1 hq.1, hp.2.1, hq.2.1]
  · rw [leadingCoeff_mul, hp.2.2, hq.2.2]

lemma hasDegLC_pow {p : ℚ[X]} {d : ℕ} {c : ℚ} (hp : HasDegLC p d c) (k : ℕ) :
    HasDegLC (p ^ k) (k * d) (c ^ k) := by
  refine ⟨pow_ne_zero k hp.1, ?_, ?_⟩
  · rw [natDegree_pow, hp.2.1]
  · rw [leadingCoeff_pow, hp.2.2]

lemma hasDegLC_X_pow_mul {p : ℚ[X]} {d : ℕ} {c : ℚ} (k : ℕ)
    (hp : HasDegLC p d c) :
    HasDegLC (X ^ k * p) (k + d) c := by
  refine ⟨mul_ne_zero (pow_ne_zero k X_ne_zero) hp.1, ?_, ?_⟩
  · rw [natDegree_mul (pow_ne_zero k X_ne_zero) hp.1, natDegree_X_pow, hp.2.1]
  · rw [leadingCoeff_mul, leadingCoeff_X_pow, hp.2.2, one_mul]

lemma hasDegLC_X_pow (k : ℕ) : HasDegLC (X ^ k : ℚ[X]) k 1 := by
  refine ⟨pow_ne_zero k X_ne_zero, natDegree_X_pow k, leadingCoeff_X_pow k⟩

lemma hasDegLC_mul3 {p q r : ℚ[X]} {d1 d2 d3 : ℕ} {c1 c2 c3 : ℚ}
    (hp : HasDegLC p d1 c1) (hq : HasDegLC q d2 c2) (hr : HasDegLC r d3 c3) :
    HasDegLC (p * q * r) (d1 + d2 + d3) (c1 * c2 * c3) := by
  have h := hasDegLC_mul (hasDegLC_mul hp hq) hr
  simpa [add_assoc] using h

lemma hasDegLC_mul4 {p q r s : ℚ[X]} {d1 d2 d3 d4 : ℕ} {c1 c2 c3 c4 : ℚ}
    (hp : HasDegLC p d1 c1) (hq : HasDegLC q d2 c2)
    (hr : HasDegLC r d3 c3) (hs : HasDegLC s d4 c4) :
    HasDegLC (p * q * r * s) (d1 + d2 + d3 + d4) (c1 * c2 * c3 * c4) := by
  have h := hasDegLC_mul (hasDegLC_mul (hasDegLC_mul hp hq) hr) hs
  simpa [add_assoc] using h

lemma hasDegLC_sub_of_equal_deg {p q : ℚ[X]} {d : ℕ} {c1 c2 : ℚ}
    (hp : HasDegLC p d c1) (hq : HasDegLC q d c2) (hne : c1 ≠ c2) :
    HasDegLC (p - q) d (c1 - c2) := by
  have hpdeg : p.natDegree = d := hp.2.1
  have hqdeg : q.natDegree = d := hq.2.1
  have hle : (p - q).natDegree ≤ d := by
    have h := natDegree_sub_le p q
    rw [hpdeg, hqdeg] at h
    simpa using h
  have hcoeff : (p - q).coeff d ≠ 0 := by
    rw [coeff_sub]
    have h1 : p.coeff d = c1 := by
      rw [← hpdeg]
      exact hp.2.2
    have h2 : q.coeff d = c2 := by
      rw [← hqdeg]
      exact hq.2.2
    rw [h1, h2]
    exact sub_ne_zero.mpr hne
  have hge : d ≤ (p - q).natDegree := le_natDegree_of_ne_zero hcoeff
  have hdeg : (p - q).natDegree = d := le_antisymm hle hge
  have hne_pq : p ≠ q := by
    intro hpq
    apply hne
    rw [← hp.2.2, ← hq.2.2, hpq]
  have hcoeff_d : (p - q).coeff d = c1 - c2 := by
    rw [coeff_sub]
    have h1 : p.coeff d = c1 := by
      rw [← hpdeg]
      exact hp.2.2
    have h2 : q.coeff d = c2 := by
      rw [← hqdeg]
      exact hq.2.2
    rw [h1, h2]
  have hlc : (p - q).leadingCoeff = c1 - c2 := by
    rw [leadingCoeff, hdeg, hcoeff_d]
  exact ⟨sub_ne_zero.mpr hne_pq, hdeg, hlc⟩

lemma hasDegLC_sixteen_mul_sq (b : ℚ) :
    HasDegLC (C 16 * (X + C b) ^ 2 : ℚ[X]) 2 16 := by
  have h := hasDegLC_C_mul (a := (16 : ℚ)) (by norm_num) (hasDegLC_X_add_C_sq b)
  simpa using h

lemma targetLC_of_odd {n : ℕ} (h : n % 2 = 1) : targetLC n = (n : ℚ) := by
  unfold targetLC
  simp [h]

lemma targetLC_of_even {n : ℕ} (h : n % 2 ≠ 1) : targetLC n = (n : ℚ) / 2 := by
  unfold targetLC
  simp [h]

lemma targetLC_odd (m : ℕ) : targetLC (2*m+1) = (2*m+1 : ℚ) := by
  rw [targetLC_of_odd (by omega : (2*m+1) % 2 = 1)]
  push_cast
  ring

lemma targetLC_even (m : ℕ) : targetLC (2*m) = (m : ℚ) := by
  have h : (2*m) % 2 ≠ 1 := by omega
  rw [targetLC_of_even h]
  push_cast
  ring

lemma lc_odd_even (m : ℕ) (hm : 2 ≤ m) (h : m % 2 = 0) :
    16 * targetLC (m+2) * (targetLC m) ^ 3 -
        targetLC (m-1) * (targetLC (m+1)) ^ 3 = (2*m+1 : ℚ) := by
  have hm0 : m % 2 ≠ 1 := by omega
  have h2 : (m+2) % 2 ≠ 1 := by omega
  have h1 : (m+1) % 2 = 1 := by omega
  have hm1 : (m-1) % 2 = 1 := by omega
  rw [targetLC_of_even hm0, targetLC_of_even h2, targetLC_of_odd h1,
    targetLC_of_odd hm1, Nat.cast_sub (by omega : 1 ≤ m)]
  push_cast
  ring

lemma lc_odd_odd (m : ℕ) (hm : 2 ≤ m) (h : m % 2 = 1) :
    targetLC (m+2) * (targetLC m) ^ 3 -
        16 * targetLC (m-1) * (targetLC (m+1)) ^ 3 = (2*m+1 : ℚ) := by
  have hm1 : m % 2 = 1 := h
  have h2 : (m+2) % 2 = 1 := by omega
  have hm2 : (m-1) % 2 ≠ 1 := by omega
  have hp1 : (m+1) % 2 ≠ 1 := by omega
  rw [targetLC_of_odd hm1, targetLC_of_odd h2, targetLC_of_even hm2,
    targetLC_of_even hp1, Nat.cast_sub (by omega : 1 ≤ m)]
  push_cast
  ring

lemma lc_even_even (m : ℕ) (hm : 2 ≤ m) (h : m % 2 = 0) :
    targetLC (m+2) * (targetLC (m-1)) ^ 2 -
        targetLC (m-2) * (targetLC (m+1)) ^ 2 = 2 := by
  have h2 : (m+2) % 2 ≠ 1 := by omega
  have hm2 : (m-2) % 2 ≠ 1 := by omega
  have hm1 : (m-1) % 2 = 1 := by omega
  have hp1 : (m+1) % 2 = 1 := by omega
  rw [targetLC_of_even h2, targetLC_of_even hm2, targetLC_of_odd hm1,
    targetLC_of_odd hp1, Nat.cast_sub (by omega : 1 ≤ m),
    Nat.cast_sub (by omega : 2 ≤ m)]
  push_cast
  ring

lemma lc_even_odd (m : ℕ) (hm : 2 ≤ m) (h : m % 2 = 1) :
    targetLC (m+2) * (targetLC (m-1)) ^ 2 -
        targetLC (m-2) * (targetLC (m+1)) ^ 2 = 1 := by
  have h2 : (m+2) % 2 = 1 := by omega
  have hm2 : (m-2) % 2 = 1 := by omega
  have hm1 : (m-1) % 2 ≠ 1 := by omega
  have hp1 : (m+1) % 2 ≠ 1 := by omega
  rw [targetLC_of_odd h2, targetLC_of_odd hm2, targetLC_of_even hm1,
    targetLC_of_even hp1, Nat.cast_sub (by omega : 1 ≤ m),
    Nat.cast_sub (by omega : 2 ≤ m)]
  push_cast
  ring

end DegreeLC

section MainTheorem

lemma divPolyG_deg_lc (b : ℚ) :
    ∀ n : ℕ, 1 ≤ n →
      HasDegLC (divPolyG b n) (targetDegU n) (targetLC n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases n with _ | _ | _ | _ | _ | N
    · omega
    · -- n = 1
      have hd : targetDegU 1 = 0 := by norm_num [targetDegU]
      have hl : targetLC 1 = 1 := by norm_num [targetLC]
      rw [hd, hl]
      simpa [divPolyG] using hasDegLC_one
    · -- n = 2
      have hd : targetDegU 2 = 0 := by norm_num [targetDegU]
      have hl : targetLC 2 = 1 := by norm_num [targetLC]
      rw [hd, hl]
      simpa [divPolyG] using hasDegLC_one
    · -- n = 3
      have hd : targetDegU 3 = 1 := by norm_num [targetDegU]
      have hl : targetLC 3 = 3 := by norm_num [targetLC]
      rw [hd, hl]
      have h := hasDegLC_C_mul (a := (3 : ℚ)) (by norm_num) (hasDegLC_X_add_C (4 * b))
      simpa [divPolyG] using h
    · -- n = 4
      have hd : targetDegU 4 = 2 := by norm_num [targetDegU]
      have hl : targetLC 4 = 2 := by norm_num [targetLC]
      rw [hd, hl]
      have h := hasDegLC_C_mul (a := (2 : ℚ)) (by norm_num) (hasDegLC_quadratic b)
      simpa [divPolyG] using h
    · -- n = N + 5
      have hn5 : 5 ≤ N + 5 := by omega
      simp only [divPolyG]
      set m := (N + 5) / 2 with hm_def
      have hmge : 2 ≤ m := by omega
      split_ifs with hodd hm_even
      · -- N+5 odd, m even
        have hn_eq : N + 5 = 2*m + 1 := by omega
        have hm_even' : m % 2 = 0 := hm_even
        have hm2_ne : (m + 2) % 2 = 0 := by omega
        -- compute term1 and term2
        have hGm2 : HasDegLC (divPolyG b (m+2)) (targetDegU (m+2)) (targetLC (m+2)) :=
          ih (m+2) (by omega) (by omega)
        have hGm : HasDegLC (divPolyG b m) (targetDegU m) (targetLC m) :=
          ih m (by omega) (by omega)
        have hGm1 : HasDegLC (divPolyG b (m-1)) (targetDegU (m-1)) (targetLC (m-1)) :=
          ih (m-1) (by omega) (by omega)
        have hGmp1 : HasDegLC (divPolyG b (m+1)) (targetDegU (m+1)) (targetLC (m+1)) :=
          ih (m+1) (by omega) (by omega)
        have hA : HasDegLC
            (C 16 * (X + C b) ^ 2 * X ^ (delta3 m) * divPolyG b (m + 2) *
                (divPolyG b m) ^ 3)
            (2 + delta3 m + targetDegU (m+2) + 3 * targetDegU m)
            (16 * targetLC (m+2) * (targetLC m)^3) := by
          have h1 := hasDegLC_sixteen_mul_sq b
          have h2 := hasDegLC_X_pow (delta3 m)
          have h4 := hasDegLC_pow hGm 3
          simpa [add_assoc, mul_assoc] using hasDegLC_mul4 h1 h2 hGm2 h4
        have hB : HasDegLC
            (X ^ (delta3 (m + 1)) * divPolyG b (m - 1) *
                (divPolyG b (m + 1)) ^ 3)
            (delta3 (m+1) + targetDegU (m-1) + 3 * targetDegU (m+1))
            (targetLC (m-1) * (targetLC (m+1))^3) := by
          have h2 := hasDegLC_X_pow (delta3 (m+1))
          have h4 := hasDegLC_pow hGmp1 3
          simpa [add_assoc, mul_assoc] using hasDegLC_mul3 h2 hGm1 h4
        have harith := arith_odd_even_all m hmge hm_even'
        have hA' : HasDegLC
            (C 16 * (X + C b) ^ 2 * X ^ (delta3 m) * divPolyG b (m + 2) *
                (divPolyG b m) ^ 3)
            (targetDegU (2*m+1))
            (16 * targetLC (m+2) * (targetLC m)^3) := by
          refine ⟨hA.1, ?_, hA.2.2⟩
          rw [hA.2.1]
          exact harith.1.symm
        have hB' : HasDegLC
            (X ^ (delta3 (m + 1)) * divPolyG b (m - 1) *
                (divPolyG b (m + 1)) ^ 3)
            (targetDegU (2*m+1))
            (targetLC (m-1) * (targetLC (m+1))^3) := by
          refine ⟨hB.1, ?_, hB.2.2⟩
          rw [hB.2.1]
          exact harith.2.symm
        have hne : 16 * targetLC (m+2) * (targetLC m)^3 ≠
            targetLC (m-1) * (targetLC (m+1))^3 := by
          intro heq
          have hpos : (2*m+1 : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2*m+1 ≠ 0)
          apply hpos
          rw [← lc_odd_even m hmge hm_even']
          simp [heq]
        have hdiff := hasDegLC_sub_of_equal_deg hA' hB' hne
        rw [hn_eq]
        refine ⟨hdiff.1, hdiff.2.1, ?_⟩
        rw [hdiff.2.2, targetLC_odd m]
        exact lc_odd_even m hmge hm_even'
      · -- N+5 odd, m odd
        have hm_odd : m % 2 = 1 := by omega
        have hn_eq : N + 5 = 2*m + 1 := by omega
        have hGm2 : HasDegLC (divPolyG b (m+2)) (targetDegU (m+2)) (targetLC (m+2)) :=
          ih (m+2) (by omega) (by omega)
        have hGm : HasDegLC (divPolyG b m) (targetDegU m) (targetLC m) :=
          ih m (by omega) (by omega)
        have hGm1 : HasDegLC (divPolyG b (m-1)) (targetDegU (m-1)) (targetLC (m-1)) :=
          ih (m-1) (by omega) (by omega)
        have hGmp1 : HasDegLC (divPolyG b (m+1)) (targetDegU (m+1)) (targetLC (m+1)) :=
          ih (m+1) (by omega) (by omega)
        have hA : HasDegLC
            (X ^ (delta3 m) * divPolyG b (m + 2) * (divPolyG b m) ^ 3)
            (delta3 m + targetDegU (m+2) + 3 * targetDegU m)
            (targetLC (m+2) * (targetLC m)^3) := by
          have h1 := hasDegLC_X_pow (delta3 m)
          have h3 := hasDegLC_pow hGm 3
          simpa [add_assoc, mul_assoc] using hasDegLC_mul3 h1 hGm2 h3
        have hB : HasDegLC
            (C 16 * (X + C b) ^ 2 * X ^ (delta3 (m + 1)) *
                divPolyG b (m - 1) * (divPolyG b (m + 1)) ^ 3)
            (2 + delta3 (m+1) + targetDegU (m-1) + 3 * targetDegU (m+1))
            (16 * targetLC (m-1) * (targetLC (m+1))^3) := by
          have h1 := hasDegLC_sixteen_mul_sq b
          have h2 := hasDegLC_X_pow (delta3 (m+1))
          have h4 := hasDegLC_pow hGmp1 3
          simpa [add_assoc, mul_assoc] using hasDegLC_mul4 h1 h2 hGm1 h4
        have harith := arith_odd_odd_all m hmge hm_odd
        have hA' : HasDegLC
            (X ^ (delta3 m) * divPolyG b (m + 2) * (divPolyG b m) ^ 3)
            (targetDegU (2*m+1))
            (targetLC (m+2) * (targetLC m)^3) := by
          refine ⟨hA.1, ?_, hA.2.2⟩
          rw [hA.2.1]
          exact harith.1.symm
        have hB' : HasDegLC
            (C 16 * (X + C b) ^ 2 * X ^ (delta3 (m + 1)) *
                divPolyG b (m - 1) * (divPolyG b (m + 1)) ^ 3)
            (targetDegU (2*m+1))
            (16 * targetLC (m-1) * (targetLC (m+1))^3) := by
          refine ⟨hB.1, ?_, hB.2.2⟩
          rw [hB.2.1]
          exact harith.2.symm
        have hne : targetLC (m+2) * (targetLC m)^3 ≠
            16 * targetLC (m-1) * (targetLC (m+1))^3 := by
          intro heq
          have hpos : (2*m+1 : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2*m+1 ≠ 0)
          apply hpos
          rw [← lc_odd_odd m hmge hm_odd]
          simp [heq]
        have hdiff := hasDegLC_sub_of_equal_deg hA' hB' hne
        rw [hn_eq]
        refine ⟨hdiff.1, hdiff.2.1, ?_⟩
        rw [hdiff.2.2, targetLC_odd m]
        exact lc_odd_odd m hmge hm_odd
      · -- N+5 even
        have hn_eq : N + 5 = 2*m := by omega
        have hm3 : 3 ≤ m := by omega
        have hGm2p : HasDegLC (divPolyG b (m+2)) (targetDegU (m+2)) (targetLC (m+2)) :=
          ih (m+2) (by omega) (by omega)
        have hGm : HasDegLC (divPolyG b m) (targetDegU m) (targetLC m) :=
          ih m (by omega) (by omega)
        have hGm1 : HasDegLC (divPolyG b (m-1)) (targetDegU (m-1)) (targetLC (m-1)) :=
          ih (m-1) (by omega) (by omega)
        have hGm2 : HasDegLC (divPolyG b (m-2)) (targetDegU (m-2)) (targetLC (m-2)) :=
          ih (m-2) (by omega) (by omega)
        have hGmp1 : HasDegLC (divPolyG b (m+1)) (targetDegU (m+1)) (targetLC (m+1)) :=
          ih (m+1) (by omega) (by omega)
        set H1 := delta3 (m+2) + targetDegU (m+2) + 2 * targetDegU (m-1)
        have hA : HasDegLC
            (X ^ (delta3 (m + 2)) * divPolyG b (m + 2) *
                (divPolyG b (m - 1)) ^ 2)
            H1 (targetLC (m+2) * (targetLC (m-1))^2) := by
          have h1 := hasDegLC_X_pow (delta3 (m+2))
          have h3 := hasDegLC_pow hGm1 2
          simpa [H1, add_assoc, mul_assoc] using hasDegLC_mul3 h1 hGm2p h3
        have hB2 : HasDegLC
            (X ^ (delta3 (m + 1)) * divPolyG b (m - 2) *
                (divPolyG b (m + 1)) ^ 2)
            (delta3 (m+1) + targetDegU (m-2) + 2 * targetDegU (m+1))
            (targetLC (m-2) * (targetLC (m+1))^2) := by
          have h1 := hasDegLC_X_pow (delta3 (m+1))
          have h3 := hasDegLC_pow hGmp1 2
          simpa [add_assoc, mul_assoc] using hasDegLC_mul3 h1 hGm2 h3
        have harith := arith_even_all m hm3
        have hHeq : delta3 (m+2) + targetDegU (m+2) + 2 * targetDegU (m-1) =
            delta3 (m+1) + targetDegU (m-2) + 2 * targetDegU (m+1) := by
          have e1 := harith.1
          have e2 := harith.2
          omega
        have hB : HasDegLC
            (X ^ (delta3 (m + 1)) * divPolyG b (m - 2) *
                (divPolyG b (m + 1)) ^ 2)
            H1 (targetLC (m-2) * (targetLC (m+1))^2) := by
          refine ⟨hB2.1, ?_, hB2.2.2⟩
          rw [hB2.2.1]
          exact hHeq.symm
        have hne : targetLC (m+2) * (targetLC (m-1))^2 ≠
            targetLC (m-2) * (targetLC (m+1))^2 := by
          intro heq
          have hz : targetLC (m+2) * (targetLC (m-1))^2 -
              targetLC (m-2) * (targetLC (m+1))^2 = 0 := sub_eq_zero.mpr heq
          by_cases hme : m % 2 = 0
          · have hval := lc_even_even m (by omega) hme
            have : (2 : ℚ) = 0 := by rw [← hval]; exact hz
            norm_num at this
          · have hmo : m % 2 = 1 := by omega
            have hval := lc_even_odd m (by omega) hmo
            have : (1 : ℚ) = 0 := by rw [← hval]; exact hz
            norm_num at this
        have hdiff := hasDegLC_sub_of_equal_deg hA hB hne
        have hprod := hasDegLC_mul hGm hdiff
        rw [hn_eq]
        refine ⟨hprod.1, ?_, ?_⟩
        · rw [hprod.2.1]
          rw [harith.1]
          dsimp [H1]
          omega
        · rw [hprod.2.2]
          by_cases hme : m % 2 = 0
          · rw [targetLC_even m, lc_even_even m (by omega) hme]
            rw [targetLC_of_even (by omega : m % 2 ≠ 1)]
            ring
          · have hmo : m % 2 = 1 := by omega
            rw [targetLC_even m, lc_even_odd m (by omega) hmo]
            rw [targetLC_of_odd hmo]
            ring

theorem divPolyG_natDegree (b : ℚ) {n : ℕ} (hn : 1 ≤ n) :
    (divPolyG b n).natDegree = targetDegU n :=
  (divPolyG_deg_lc b n hn).2.1

theorem divPolyG_leadingCoeff (b : ℚ) {n : ℕ} (hn : 1 ≤ n) :
    (divPolyG b n).leadingCoeff = targetLC n :=
  (divPolyG_deg_lc b n hn).2.2

theorem divPolyG_three_compression (b : ℚ) {n : ℕ} (hn : 1 ≤ n) :
    3 * (divPolyG b n).natDegree + delta3 n = targetDegX n := by
  rw [divPolyG_natDegree b hn]
  exact targetDegX_relation n hn

theorem divPolyG_quadratic_barrier (b : ℚ) {n : ℕ} (hn : 1 ≤ n) :
    n ^ 2 ≤ 6 * (divPolyG b n).natDegree + 6 := by
  rw [divPolyG_natDegree b hn]
  exact targetDegU_barrier n hn

/-- Bundled statement `ECDLP.R901J0.H2`. -/
theorem H2 :
    ∀ (b : ℚ) (n : ℕ), 1 ≤ n →
      (divPolyG b n).natDegree = targetDegU n ∧
        (divPolyG b n).leadingCoeff = targetLC n ∧
        3 * (divPolyG b n).natDegree + delta3 n = targetDegX n ∧
        n ^ 2 ≤ 6 * (divPolyG b n).natDegree + 6 := by
  intro b n hn
  exact ⟨divPolyG_natDegree b hn, divPolyG_leadingCoeff b hn,
    divPolyG_three_compression b hn, divPolyG_quadratic_barrier b hn⟩

end MainTheorem

end ECDLP.R901J0
