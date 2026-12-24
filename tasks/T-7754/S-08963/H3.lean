import Mathlib

/-!
Standalone Lean 4 + Mathlib proof of ECDLP.R901J0.H3.  The `u = x^3`
compression definitions and degree/leading-coefficient infrastructure follow the
verified R901J0.H1 (S-08549) and R901J0.H2 (S-08583) results, reproduced inline
here so the file is self-contained.  The new H3 descent and `mu_6`-Lattes
degree/monicity theorems are in the H3Descent, H3Degree and H3Main sections.
-/

/-!
# ECDLP.R901J0.H1: exact `u = x^3` compression of `j = 0` division polynomials

For `E_b : y^2 = x^3 + b` over any commutative ring `R` we work with the
normalized division polynomial `divPolyF b n` in `x` alone: for odd `n` it is
the classical division polynomial `psi_n` and for even `n` it is `psi_n/(2y)`.
The pure-`u` recurrence `divPolyG b n` records the same polynomials after
writing `u = x^3`.

The main theorem proves by strong induction that
`divPolyF b n = X^(delta3 n) * (divPolyG b n).comp (X^3)`, where
`delta3 n = 1` exactly when `3 | n` and `0` otherwise.  As a corollary we
obtain the strict `mu_3`-invariance / beta-equivariance.
-/

open Polynomial

namespace ECDLP.R901J0

variable {R : Type*} [CommRing R]

/-- The exponent of `x` left over when an `x`-only `j = 0` division polynomial
is compressed in `u = x^3`: `1` for multiples of `3`, `0` otherwise. -/
def delta3 (n : ℕ) : ℕ := if n % 3 = 0 then 1 else 0

/-- Normalized `x`-only division polynomials of `E_b : y^2 = x^3 + b`.
For odd `n` this is `psi_n`; for even `n` it is `psi_n / (2y)`.  The
recurrences are division-free and therefore valid over any commutative ring. -/
noncomputable def divPolyF (b : R) : ℕ → R[X]
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => C 3 * (X ^ 4 + C (4 * b) * X)
  | 4 => C 2 * (X ^ 6 + C (20 * b) * X ^ 3 + C (-8 * b ^ 2))
  | N + 5 =>
      let m := (N + 5) / 2
      if (N + 5) % 2 = 1 then
        if m % 2 = 0 then
          C 16 * (X ^ 3 + C b) ^ 2 * divPolyF b (m + 2) * (divPolyF b m) ^ 3 -
            divPolyF b (m - 1) * (divPolyF b (m + 1)) ^ 3
        else
          divPolyF b (m + 2) * (divPolyF b m) ^ 3 -
            C 16 * (X ^ 3 + C b) ^ 2 * divPolyF b (m - 1) * (divPolyF b (m + 1)) ^ 3
      else
        divPolyF b m * (divPolyF b (m + 2) * (divPolyF b (m - 1)) ^ 2 -
          divPolyF b (m - 2) * (divPolyF b (m + 1)) ^ 2)
termination_by n => n
decreasing_by all_goals omega

/-- Pure-`u` compressed `j = 0` division polynomial recurrence `G_n(u)` with
`u = x^3`. -/
noncomputable def divPolyG (b : R) : ℕ → R[X]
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
            X ^ (delta3 (m + 1)) * divPolyG b (m - 1) * (divPolyG b (m + 1)) ^ 3
        else
          X ^ (delta3 m) * divPolyG b (m + 2) * (divPolyG b m) ^ 3 -
            C 16 * (X + C b) ^ 2 * X ^ (delta3 (m + 1)) * divPolyG b (m - 1) *
              (divPolyG b (m + 1)) ^ 3
      else
        divPolyG b m * (X ^ (delta3 (m + 2)) * divPolyG b (m + 2) *
            (divPolyG b (m - 1)) ^ 2 -
          X ^ (delta3 (m + 1)) * divPolyG b (m - 2) * (divPolyG b (m + 1)) ^ 2)
termination_by n => n
decreasing_by all_goals omega

/-- Main H1 compression identity, valid for all `n` over any commutative ring
`R` and any parameter `b : R`. -/
theorem divPoly_compression (b : R) :
    ∀ n : ℕ, divPolyF b n = X ^ (delta3 n) * (divPolyG b n).comp (X ^ 3) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | _ | N
    · simp [divPolyF, divPolyG, delta3]
    · simp [divPolyF, divPolyG, delta3]
    · simp [divPolyF, divPolyG, delta3]
    · simp [divPolyF, divPolyG, delta3]
      simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, map_natCast]
      ring
    · simp [divPolyF, divPolyG, delta3]
      simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, map_natCast]
      ring
    · simp only [divPolyF, divPolyG]
      set m := (N + 5) / 2 with hm_def
      have hmge : 2 ≤ m := by omega
      split_ifs with hN hm2
      · -- N+5 odd, m even
        have hNeq : N + 5 = 2 * m + 1 := by omega
        rw [ih (m + 2) (by omega), ih m (by omega), ih (m - 1) (by omega),
          ih (m + 1) (by omega)]
        have hlt3 : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
        interval_cases h3 : m % 3 <;>
          (have h1 : (m + 1) % 3 = (m % 3 + 1) % 3 := by omega
           have h2 : (m + 2) % 3 = (m % 3 + 2) % 3 := by omega
           have hm1 : (m - 1) % 3 = (m % 3 + 2) % 3 := by omega
           have hN3 : (N + 5) % 3 = (2 * (m % 3) + 1) % 3 := by omega
           simp [delta3, h3, h1, h2, hm1, hN3]
           try simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, map_natCast]
           ring)
      · -- N+5 odd, m odd
        have hNeq : N + 5 = 2 * m + 1 := by omega
        rw [ih (m + 2) (by omega), ih m (by omega), ih (m - 1) (by omega),
          ih (m + 1) (by omega)]
        have hlt3 : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
        interval_cases h3 : m % 3 <;>
          (have h1 : (m + 1) % 3 = (m % 3 + 1) % 3 := by omega
           have h2 : (m + 2) % 3 = (m % 3 + 2) % 3 := by omega
           have hm1 : (m - 1) % 3 = (m % 3 + 2) % 3 := by omega
           have hN3 : (N + 5) % 3 = (2 * (m % 3) + 1) % 3 := by omega
           simp [delta3, h3, h1, h2, hm1, hN3]
           try simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, map_natCast]
           ring)
      · -- N+5 even
        have hNeq : N + 5 = 2 * m := by omega
        rw [ih (m + 2) (by omega), ih m (by omega), ih (m - 1) (by omega),
          ih (m - 2) (by omega), ih (m + 1) (by omega)]
        have hlt3 : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
        interval_cases h3 : m % 3 <;>
          (have h1 : (m + 1) % 3 = (m % 3 + 1) % 3 := by omega
           have h2 : (m + 2) % 3 = (m % 3 + 2) % 3 := by omega
           have hm1 : (m - 1) % 3 = (m % 3 + 2) % 3 := by omega
           have hm2' : (m - 2) % 3 = (m % 3 + 1) % 3 := by omega
           have hN3 : (N + 5) % 3 = (2 * (m % 3)) % 3 := by omega
           simp [delta3, h3, h1, h2, hm1, hm2', hN3]
           try simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, map_natCast]
           ring)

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

end MainTheorem


/-! ## Part H3: `mu_6`-Lattes descent and degree data -/

section H3Descent

/-- Normalized `psi_n^2` factor of `x([n]P) = phi_n / psi_n^2` for `j = 0`.
For odd `n` it is `psi_n^2`; for even `n` it is `psi_n^2 / 1` cleared of
the `y^2 = x^3 + b` denominator, namely `4 * (x^3 + b) * F_n^2`. -/
noncomputable def psiSqPoly (b : R) (n : ℕ) : R[X] :=
  if n = 0 then 0
  else if n % 2 = 1 then (divPolyF b n) ^ 2
  else C 4 * (X ^ 3 + C b) * (divPolyF b n) ^ 2

/-- Normalized numerator `phi_n` of `x([n]P) = phi_n / psi_n^2` for `j = 0`. -/
noncomputable def phiPoly (b : R) (n : ℕ) : R[X] :=
  if n = 0 then 0
  else if n % 2 = 1 then
    X * (divPolyF b n) ^ 2 -
      C 4 * (X ^ 3 + C b) * divPolyF b (n - 1) * divPolyF b (n + 1)
  else
    C 4 * X * (X ^ 3 + C b) * (divPolyF b n) ^ 2 -
      divPolyF b (n - 1) * divPolyF b (n + 1)

/-- Compressed denominator `D_n(u)` of the `mu_6`-Lattes map
`u([n]P) = u * (H_n(u) / D_n(u))^3` for `u = x^3`. -/
noncomputable def lattesD (b : R) (n : ℕ) : R[X] :=
  if n = 0 then 0
  else if n % 2 = 1 then
    X ^ (delta3 n) * (divPolyG b n) ^ 2
  else
    C 4 * (X + C b) * X ^ (delta3 n) * (divPolyG b n) ^ 2

/-- Compressed numerator factor `H_n(u)` of the `mu_6`-Lattes map
`u([n]P) = u * (H_n(u) / D_n(u))^3` for `u = x^3`. -/
noncomputable def lattesH (b : R) (n : ℕ) : R[X] :=
  if n = 0 then 0
  else if n % 2 = 1 then
    X ^ (delta3 n) * (divPolyG b n) ^ 2 -
      C 4 * (X + C b) * divPolyG b (n - 1) * divPolyG b (n + 1)
  else
    C 4 * X ^ (delta3 n) * (X + C b) * (divPolyG b n) ^ 2 -
      divPolyG b (n - 1) * divPolyG b (n + 1)

lemma delta3_val (n : ℕ) : delta3 n = 0 ∨ delta3 n = 1 := by
  unfold delta3; split_ifs <;> simp

/-- Universal denominator descent. -/
theorem psiSq_descent (b : R) :
    ∀ n : ℕ, 1 ≤ n →
      X ^ (delta3 n) * psiSqPoly b n = (lattesD b n).comp (X ^ 3) := by
  intro n hn
  have hmod2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod2 with h2 | h2
  · have hne : n ≠ 0 := by omega
    have hpar : ¬ (n % 2 = 1) := by omega
    rw [psiSqPoly, if_neg hne, if_neg hpar, lattesD, if_neg hne, if_neg hpar]
    rw [divPoly_compression b n]
    rcases delta3_val n with hδ | hδ <;>
      (rw [hδ]
       simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp,
         Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
         Polynomial.natCast_comp, Polynomial.ofNat_comp, Polynomial.one_comp]
       ring)
  · have hne : n ≠ 0 := by omega
    have hpar : n % 2 = 1 := h2
    rw [psiSqPoly, if_neg hne, if_pos hpar, lattesD, if_neg hne, if_pos hpar]
    rw [divPoly_compression b n]
    rcases delta3_val n with hδ | hδ <;>
      (rw [hδ]
       simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp,
         Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
         Polynomial.natCast_comp, Polynomial.ofNat_comp, Polynomial.one_comp]
       ring)

/-- Universal numerator descent. -/
theorem phi_descent (b : R) :
    ∀ n : ℕ, 1 ≤ n →
      X ^ (delta3 n) * phiPoly b n = X * (lattesH b n).comp (X ^ 3) := by
  intro n hn
  have hne : n ≠ 0 := by omega
  have hcases : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
  · -- n ≡ 0 mod 6
    have hpar : n % 2 = 0 := by omega
    have hδn : delta3 n = 1 := by
      unfold delta3
      rw [if_pos (by omega : n % 3 = 0)]
    have hδm : delta3 (n - 1) = 0 := by
      unfold delta3
      rw [if_neg (by omega : ¬ (n - 1) % 3 = 0)]
    have hδp : delta3 (n + 1) = 0 := by
      unfold delta3
      rw [if_neg (by omega : ¬ (n + 1) % 3 = 0)]
    rw [phiPoly, if_neg hne, if_neg (by omega : ¬ n % 2 = 1), lattesH, if_neg hne,
      if_neg (by omega : ¬ n % 2 = 1)]
    rw [divPoly_compression b n, divPoly_compression b (n - 1), divPoly_compression b (n + 1),
      hδn, hδm, hδp]
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
      Polynomial.natCast_comp, Polynomial.ofNat_comp, Polynomial.one_comp]
    ring
  · -- n ≡ 1 mod 6
    have hpar : n % 2 = 1 := by omega
    have hδn : delta3 n = 0 := by
      unfold delta3
      rw [if_neg (by omega : ¬ n % 3 = 0)]
    have hδm : delta3 (n - 1) = 1 := by
      unfold delta3
      rw [if_pos (by omega : (n - 1) % 3 = 0)]
    have hδp : delta3 (n + 1) = 0 := by
      unfold delta3
      rw [if_neg (by omega : ¬ (n + 1) % 3 = 0)]
    rw [phiPoly, if_neg hne, if_pos hpar, lattesH, if_neg hne, if_pos hpar]
    rw [divPoly_compression b n, divPoly_compression b (n - 1), divPoly_compression b (n + 1),
      hδn, hδm, hδp]
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
      Polynomial.natCast_comp, Polynomial.ofNat_comp, Polynomial.one_comp]
    ring
  · -- n ≡ 2 mod 6
    have hpar : n % 2 = 0 := by omega
    have hδn : delta3 n = 0 := by
      unfold delta3
      rw [if_neg (by omega : ¬ n % 3 = 0)]
    have hδm : delta3 (n - 1) = 0 := by
      unfold delta3
      rw [if_neg (by omega : ¬ (n - 1) % 3 = 0)]
    have hδp : delta3 (n + 1) = 1 := by
      unfold delta3
      rw [if_pos (by omega : (n + 1) % 3 = 0)]
    rw [phiPoly, if_neg hne, if_neg (by omega : ¬ n % 2 = 1), lattesH, if_neg hne,
      if_neg (by omega : ¬ n % 2 = 1)]
    rw [divPoly_compression b n, divPoly_compression b (n - 1), divPoly_compression b (n + 1),
      hδn, hδm, hδp]
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
      Polynomial.natCast_comp, Polynomial.ofNat_comp, Polynomial.one_comp]
    ring
  · -- n ≡ 3 mod 6
    have hpar : n % 2 = 1 := by omega
    have hδn : delta3 n = 1 := by
      unfold delta3
      rw [if_pos (by omega : n % 3 = 0)]
    have hδm : delta3 (n - 1) = 0 := by
      unfold delta3
      rw [if_neg (by omega : ¬ (n - 1) % 3 = 0)]
    have hδp : delta3 (n + 1) = 0 := by
      unfold delta3
      rw [if_neg (by omega : ¬ (n + 1) % 3 = 0)]
    rw [phiPoly, if_neg hne, if_pos hpar, lattesH, if_neg hne, if_pos hpar]
    rw [divPoly_compression b n, divPoly_compression b (n - 1), divPoly_compression b (n + 1),
      hδn, hδm, hδp]
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
      Polynomial.natCast_comp, Polynomial.ofNat_comp, Polynomial.one_comp]
    ring
  · -- n ≡ 4 mod 6
    have hpar : n % 2 = 0 := by omega
    have hδn : delta3 n = 0 := by
      unfold delta3
      rw [if_neg (by omega : ¬ n % 3 = 0)]
    have hδm : delta3 (n - 1) = 1 := by
      unfold delta3
      rw [if_pos (by omega : (n - 1) % 3 = 0)]
    have hδp : delta3 (n + 1) = 0 := by
      unfold delta3
      rw [if_neg (by omega : ¬ (n + 1) % 3 = 0)]
    rw [phiPoly, if_neg hne, if_neg (by omega : ¬ n % 2 = 1), lattesH, if_neg hne,
      if_neg (by omega : ¬ n % 2 = 1)]
    rw [divPoly_compression b n, divPoly_compression b (n - 1), divPoly_compression b (n + 1),
      hδn, hδm, hδp]
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
      Polynomial.natCast_comp, Polynomial.ofNat_comp, Polynomial.one_comp]
    ring
  · -- n ≡ 5 mod 6
    have hpar : n % 2 = 1 := by omega
    have hδn : delta3 n = 0 := by
      unfold delta3
      rw [if_neg (by omega : ¬ n % 3 = 0)]
    have hδm : delta3 (n - 1) = 0 := by
      unfold delta3
      rw [if_neg (by omega : ¬ (n - 1) % 3 = 0)]
    have hδp : delta3 (n + 1) = 1 := by
      unfold delta3
      rw [if_pos (by omega : (n + 1) % 3 = 0)]
    rw [phiPoly, if_neg hne, if_pos hpar, lattesH, if_neg hne, if_pos hpar]
    rw [divPoly_compression b n, divPoly_compression b (n - 1), divPoly_compression b (n + 1),
      hδn, hδm, hδp]
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
      Polynomial.natCast_comp, Polynomial.ofNat_comp, Polynomial.one_comp]
    ring

end H3Descent

section H3Degree

lemma targetDegU_6q_6 (q : ℕ) : targetDegU (6*q + 6) = 6*(q+1)^2 - 1 := by
  have h : 6*q + 6 = 6*(q+1) := by ring
  rw [h, targetDegU_6q_0]

lemma hdeg_arith_odd {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    delta3 n + 2 * targetDegU n =
      1 + targetDegU (n - 1) + targetDegU (n + 1) := by
  have hcases : n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5 := by omega
  rcases hcases with h1 | h3 | h5
  · set q := n / 6 with hq_def
    have hnq : n = 6*q + 1 := by
      have h := Nat.div_add_mod n 6
      rw [← hq_def] at h
      omega
    have hq1 : 1 ≤ q := by omega
    have hm : 6*q + 1 - 1 = 6*q := by omega
    have hp : 6*q + 1 + 1 = 6*q + 2 := by omega
    rw [hnq, hm, hp, delta3_6q_1 q, targetDegU_6q_1 q, targetDegU_6q_0 q,
      targetDegU_6q_2 q]
    set Q : ℕ := q^2
    have hqQ : q ≤ Q := by
      rw [show Q = q^2 from rfl]; exact Nat.le_self_pow (n := 2) (by norm_num) q
    have hQ1 : 1 ≤ Q := by
      rw [show Q = q^2 from rfl]; exact one_le_pow₀ hq1
    omega
  · set q := n / 6 with hq_def
    have hnq : n = 6*q + 3 := by
      have h := Nat.div_add_mod n 6
      rw [← hq_def] at h
      omega
    have hm : 6*q + 3 - 1 = 6*q + 2 := by omega
    have hp : 6*q + 3 + 1 = 6*q + 4 := by omega
    rw [hnq, hm, hp, delta3_6q_3 q, targetDegU_6q_3 q, targetDegU_6q_2 q,
      targetDegU_6q_4 q]
    set Q : ℕ := q^2
    have hQ : Q = q^2 := rfl
    omega
  · set q := n / 6 with hq_def
    have hnq : n = 6*q + 5 := by
      have h := Nat.div_add_mod n 6
      rw [← hq_def] at h
      omega
    have hm : 6*q + 5 - 1 = 6*q + 4 := by omega
    have hp : 6*q + 5 + 1 = 6*q + 6 := by omega
    rw [hnq, hm, hp, delta3_6q_5 q, targetDegU_6q_5 q, targetDegU_6q_4 q,
      targetDegU_6q_6 q]
    set Q : ℕ := q^2
    have hsq : (q+1)^2 = Q + 2*q + 1 := by
      rw [show Q = q^2 from rfl]; ring
    rw [hsq]
    omega

lemma hdeg_arith_even {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    1 + delta3 n + 2 * targetDegU n =
      targetDegU (n - 1) + targetDegU (n + 1) := by
  have hcases : n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 4 := by omega
  rcases hcases with h0 | h2 | h4
  · set q := n / 6 with hq_def
    have hnq : n = 6*q := by
      have h := Nat.div_add_mod n 6
      rw [← hq_def] at h
      omega
    have hq1 : 1 ≤ q := by omega
    have hm : 6*q - 1 = 6*q - 1 := rfl
    have hp : 6*q + 1 = 6*q + 1 := rfl
    rw [hnq, delta3_6q_0 q, targetDegU_6q_0 q, targetDegU_6q_sub1 q,
      targetDegU_6q_1 q]
    set Q : ℕ := q^2
    have hQ1 : 1 ≤ Q := by
      rw [show Q = q^2 from rfl]; exact one_le_pow₀ hq1
    have hqQ : q ≤ Q := by
      rw [show Q = q^2 from rfl]; exact Nat.le_self_pow (n := 2) (by norm_num) q
    omega
  · set q := n / 6 with hq_def
    have hnq : n = 6*q + 2 := by
      have h := Nat.div_add_mod n 6
      rw [← hq_def] at h
      omega
    have hm : 6*q + 2 - 1 = 6*q + 1 := by omega
    have hp : 6*q + 2 + 1 = 6*q + 3 := by omega
    rw [hnq, hm, hp, delta3_6q_2 q, targetDegU_6q_2 q, targetDegU_6q_1 q,
      targetDegU_6q_3 q]
    set Q : ℕ := q^2
    have hQ : Q = q^2 := rfl
    omega
  · set q := n / 6 with hq_def
    have hnq : n = 6*q + 4 := by
      have h := Nat.div_add_mod n 6
      rw [← hq_def] at h
      omega
    have hm : 6*q + 4 - 1 = 6*q + 3 := by omega
    have hp : 6*q + 4 + 1 = 6*q + 5 := by omega
    rw [hnq, hm, hp, delta3_6q_4 q, targetDegU_6q_4 q, targetDegU_6q_3 q,
      targetDegU_6q_5 q]
    set Q : ℕ := q^2
    have hQ : Q = q^2 := rfl
    omega

lemma hasDegLC_C_four : HasDegLC (C (4 : ℚ) : ℚ[X]) 0 4 := by
  refine ⟨C_ne_zero.mpr (by norm_num), ?_, ?_⟩
  · simp
  · simp

lemma lattesD_deg_lc (b : ℚ) {n : ℕ} (hn : 1 ≤ n) :
    HasDegLC (lattesD b n)
      (if n % 2 = 1 then delta3 n + 2 * targetDegU n
       else 1 + delta3 n + 2 * targetDegU n) ((n : ℚ)^2) := by
  have hne : n ≠ 0 := by omega
  have hG := divPolyG_deg_lc b n hn
  have hG2 := hasDegLC_pow hG 2
  by_cases hpar : n % 2 = 1
  · rw [lattesD, if_neg hne, if_pos hpar]
    have hX := hasDegLC_X_pow (delta3 n)
    have hprod := hasDegLC_mul hX hG2
    have hlc : (1 : ℚ) * (targetLC n)^2 = (n : ℚ)^2 := by
      rw [targetLC_of_odd hpar]; ring
    refine ⟨hprod.1, ?_, ?_⟩
    · rw [hprod.2.1, if_pos hpar]
    · rw [hprod.2.2, hlc]
  · have hpar0 : n % 2 ≠ 1 := by omega
    rw [lattesD, if_neg hne, if_neg hpar0]
    have hX := hasDegLC_X_pow (delta3 n)
    have hXb := hasDegLC_X_add_C b
    have hprod := hasDegLC_mul4 hasDegLC_C_four hXb hX hG2
    have hdeg : 0 + 1 + delta3 n + 2 * targetDegU n =
        1 + delta3 n + 2 * targetDegU n := by omega
    have hlc : (4 : ℚ) * 1 * 1 * (targetLC n)^2 = (n : ℚ)^2 := by
      rw [targetLC_of_even hpar0]; ring
    refine ⟨hprod.1, ?_, ?_⟩
    · rw [hprod.2.1, hdeg, if_neg hpar0]
    · rw [hprod.2.2, hlc]

lemma lattesH_deg_lc (b : ℚ) {n : ℕ} (hn : 1 ≤ n) :
    HasDegLC (lattesH b n)
      (if n % 3 = 0 then n^2 / 3 else (n^2 - 1) / 3) 1 := by
  have hne : n ≠ 0 := by omega
  -- handle n = 1 separately
  by_cases h1 : n = 1
  · subst n
    have hH : lattesH b 1 = 1 := by
      norm_num [lattesH, delta3, divPolyG]
    have hdeg : (if (1 : ℕ) % 3 = 0 then (1 : ℕ)^2 / 3 else ((1 : ℕ)^2 - 1) / 3) = 0 := by
      norm_num
    rw [hH, hdeg]
    simpa using (hasDegLC_one : HasDegLC (1 : ℚ[X]) 0 1)
  · have hn2 : 2 ≤ n := by omega
    have hG := divPolyG_deg_lc b n hn
    have hG2 := hasDegLC_pow hG 2
    have hX := hasDegLC_X_pow (delta3 n)
    have hXb := hasDegLC_X_add_C b
    have hGm := divPolyG_deg_lc b (n - 1) (by omega)
    have hGp := divPolyG_deg_lc b (n + 1) (by omega)
    by_cases hpar : n % 2 = 1
    · -- odd n ≥ 3
      rw [lattesH, if_neg hne, if_pos hpar]
      have hn3 : 3 ≤ n := by omega
      have hT1 := hasDegLC_mul hX hG2
      have hT2raw := hasDegLC_mul4 hasDegLC_C_four hXb hGm hGp
      have harith := hdeg_arith_odd hn3 hpar
      have hdeg2 : 0 + 1 + targetDegU (n - 1) + targetDegU (n + 1) =
          delta3 n + 2 * targetDegU n := by omega
      have hT2 : HasDegLC
          (C (4 : ℚ) * (X + C b) * divPolyG b (n - 1) * divPolyG b (n + 1))
          (delta3 n + 2 * targetDegU n)
          ((4 : ℚ) * 1 * targetLC (n - 1) * targetLC (n + 1)) := by
        refine ⟨hT2raw.1, ?_, hT2raw.2.2⟩
        rw [hT2raw.2.1, hdeg2]
      have hT1' : HasDegLC (X ^ (delta3 n) * (divPolyG b n) ^ 2)
          (delta3 n + 2 * targetDegU n) ((n : ℚ)^2) := by
        refine ⟨hT1.1, ?_, ?_⟩
        · rw [hT1.2.1]
        · rw [hT1.2.2, targetLC_of_odd hpar]; ring
      have hlc2 : (4 : ℚ) * 1 * targetLC (n - 1) * targetLC (n + 1) =
          (n : ℚ)^2 - 1 := by
        have hme : (n - 1) % 2 ≠ 1 := by omega
        have hpe : (n + 1) % 2 ≠ 1 := by omega
        rw [targetLC_of_even hme, targetLC_of_even hpe]
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast
        ring
      have hT2' : HasDegLC
          (C (4 : ℚ) * (X + C b) * divPolyG b (n - 1) * divPolyG b (n + 1))
          (delta3 n + 2 * targetDegU n) ((n : ℚ)^2 - 1) := by
        rwa [hlc2] at hT2
      have hne_lc : ((n : ℚ)^2) ≠ (n : ℚ)^2 - 1 := by
        intro h
        have hpos : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        nlinarith [sq_nonneg (n : ℚ)]
      have hdiff := hasDegLC_sub_of_equal_deg hT1' hT2' hne_lc
      have hlc_one : (n : ℚ)^2 - ((n : ℚ)^2 - 1) = 1 := by ring
      have hdeg_final : delta3 n + 2 * targetDegU n =
          (if n % 3 = 0 then n^2 / 3 else (n^2 - 1) / 3) := by
        -- prove by n mod 6 cases
        have hcase6 : n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5 := by omega
        rcases hcase6 with h6 | h6 | h6
        · set q := n / 6 with hq_def
          have hnq : n = 6*q + 1 := by
            have h := Nat.div_add_mod n 6; rw [← hq_def] at h; omega
          have hnq3 : n % 3 ≠ 0 := by omega
          rw [hnq, delta3_6q_1 q, targetDegU_6q_1 q,
            if_neg (by omega : ¬ (6*q+1) % 3 = 0)]
          have hsq_tmp : (6*q+1)^2 = 36*q^2 + 12*q + 1 := by ring
          rw [hsq_tmp]
          omega
        · set q := n / 6 with hq_def
          have hnq : n = 6*q + 3 := by
            have h := Nat.div_add_mod n 6; rw [← hq_def] at h; omega
          rw [hnq, delta3_6q_3 q, targetDegU_6q_3 q,
            if_pos (by omega : (6*q+3) % 3 = 0)]
          have hsq_tmp : (6*q+3)^2 = 36*q^2 + 36*q + 9 := by ring
          rw [hsq_tmp]
          omega
        · set q := n / 6 with hq_def
          have hnq : n = 6*q + 5 := by
            have h := Nat.div_add_mod n 6; rw [← hq_def] at h; omega
          rw [hnq, delta3_6q_5 q, targetDegU_6q_5 q,
            if_neg (by omega : ¬ (6*q+5) % 3 = 0)]
          have hsq_tmp : (6*q+5)^2 = 36*q^2 + 60*q + 25 := by ring
          rw [hsq_tmp]
          omega
      refine ⟨hdiff.1, ?_, ?_⟩
      · rw [hdiff.2.1, hdeg_final]
      · rw [hdiff.2.2, hlc_one]
    · -- even n ≥ 2
      have hpar0 : n % 2 ≠ 1 := by omega
      rw [lattesH, if_neg hne, if_neg hpar0]
      have hT1raw := hasDegLC_mul4 hasDegLC_C_four hX hXb hG2
      have hT2raw := hasDegLC_mul hGm hGp
      have harith := hdeg_arith_even hn2 (by omega : n % 2 = 0)
      have hT1 : HasDegLC
          (C (4 : ℚ) * X ^ (delta3 n) * (X + C b) * (divPolyG b n) ^ 2)
          (1 + delta3 n + 2 * targetDegU n) ((n : ℚ)^2) := by
        refine ⟨hT1raw.1, ?_, ?_⟩
        · rw [hT1raw.2.1]
          omega
        · rw [hT1raw.2.2, targetLC_of_even hpar0]
          ring
      have hT2 : HasDegLC
          (divPolyG b (n - 1) * divPolyG b (n + 1))
          (targetDegU (n - 1) + targetDegU (n + 1)) ((n : ℚ)^2 - 1) := by
        refine ⟨hT2raw.1, ?_, ?_⟩
        · rw [hT2raw.2.1]
        · rw [hT2raw.2.2]
          have hmo : (n - 1) % 2 = 1 := by omega
          have hpo : (n + 1) % 2 = 1 := by omega
          rw [targetLC_of_odd hmo, targetLC_of_odd hpo]
          rw [Nat.cast_sub (by omega : 1 ≤ n)]
          push_cast
          ring
      have hT2' : HasDegLC
          (divPolyG b (n - 1) * divPolyG b (n + 1))
          (1 + delta3 n + 2 * targetDegU n) ((n : ℚ)^2 - 1) := by
        refine ⟨hT2.1, ?_, hT2.2.2⟩
        rw [hT2.2.1]
        omega
      have hne_lc : ((n : ℚ)^2) ≠ (n : ℚ)^2 - 1 := by
        intro h
        have hpos : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        nlinarith [sq_nonneg (n : ℚ)]
      have hdiff := hasDegLC_sub_of_equal_deg hT1 hT2' hne_lc
      have hlc_one : (n : ℚ)^2 - ((n : ℚ)^2 - 1) = 1 := by ring
      have hdeg_final : 1 + delta3 n + 2 * targetDegU n =
          (if n % 3 = 0 then n^2 / 3 else (n^2 - 1) / 3) := by
        have hcase6 : n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 4 := by omega
        rcases hcase6 with h6 | h6 | h6
        · set q := n / 6 with hq_def
          have hnq : n = 6*q := by
            have h := Nat.div_add_mod n 6; rw [← hq_def] at h; omega
          have hq1 : 1 ≤ q := by omega
          rw [hnq, delta3_6q_0 q, targetDegU_6q_0 q,
            if_pos (by omega : (6*q) % 3 = 0)]
          have hsq_tmp : (6*q)^2 = 36*q^2 := by ring
          rw [hsq_tmp]
          have hmul : 36*q^2 = 3*(12*q^2) := by ring
          rw [hmul]
          have hdiv : (3 * (12*q^2)) / 3 = 12*q^2 := by simp
          rw [hdiv]
          set Q : ℕ := q^2
          have hQ1 : 1 ≤ Q := by
            rw [show Q = q^2 from rfl]; exact one_le_pow₀ hq1
          omega
        · set q := n / 6 with hq_def
          have hnq : n = 6*q + 2 := by
            have h := Nat.div_add_mod n 6; rw [← hq_def] at h; omega
          rw [hnq, delta3_6q_2 q, targetDegU_6q_2 q,
            if_neg (by omega : ¬ (6*q+2) % 3 = 0)]
          have hsq_tmp : (6*q+2)^2 = 36*q^2 + 24*q + 4 := by ring
          rw [hsq_tmp]
          omega
        · set q := n / 6 with hq_def
          have hnq : n = 6*q + 4 := by
            have h := Nat.div_add_mod n 6; rw [← hq_def] at h; omega
          rw [hnq, delta3_6q_4 q, targetDegU_6q_4 q,
            if_neg (by omega : ¬ (6*q+4) % 3 = 0)]
          have hsq_tmp : (6*q+4)^2 = 36*q^2 + 48*q + 16 := by ring
          rw [hsq_tmp]
          omega
      refine ⟨hdiff.1, ?_, ?_⟩
      · rw [hdiff.2.1, hdeg_final]
      · rw [hdiff.2.2, hlc_one]

end H3Degree

section H3Main

lemma lattesH_leadingCoeff (b : ℚ) {n : ℕ} (hn : 1 ≤ n) :
    (lattesH b n).leadingCoeff = 1 :=
  (lattesH_deg_lc b hn).2.2

lemma lattesD_leadingCoeff (b : ℚ) {n : ℕ} (hn : 1 ≤ n) :
    (lattesD b n).leadingCoeff = (n : ℚ)^2 :=
  (lattesD_deg_lc b hn).2.2

lemma lattesH_natDegree (b : ℚ) {n : ℕ} (hn : 1 ≤ n) :
    (lattesH b n).natDegree =
      (if n % 3 = 0 then n^2 / 3 else (n^2 - 1) / 3) :=
  (lattesH_deg_lc b hn).2.1

lemma lattes_numerator_degree (b : ℚ) {n : ℕ} (hn : 1 ≤ n) :
    (if n % 3 = 0 then 3 * (lattesH b n).natDegree
      else 1 + 3 * (lattesH b n).natDegree) = n^2 := by
  rw [lattesH_natDegree b hn]
  by_cases h3 : n % 3 = 0
  · rw [if_pos h3, if_pos h3]
    obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h3
    have hsq : (3*q)^2 = 9*q^2 := by ring
    rw [hsq]
    have hdiv : (9*q^2) / 3 = 3*q^2 := by
      have h : 9*q^2 = 3*(3*q^2) := by ring
      rw [h]; simp
    rw [hdiv]
    ring
  · rw [if_neg h3, if_neg h3]
    have hcases : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with h1 | h2
    · set q := n / 3 with hq_def
      have hnq : n = 3*q + 1 := by
        have h := Nat.div_add_mod n 3
        rw [← hq_def] at h
        omega
      rw [hnq]
      have hsq : (3*q+1)^2 = (9*q^2 + 6*q) + 1 := by ring
      have hsub : (3*q+1)^2 - 1 = 3*(3*q^2 + 2*q) := by
        rw [hsq]; omega
      have hdiv : (3*(3*q^2 + 2*q)) / 3 = 3*q^2 + 2*q := by simp
      rw [hsub, hdiv, hsq]
      ring
    · set q := n / 3 with hq_def
      have hnq : n = 3*q + 2 := by
        have h := Nat.div_add_mod n 3
        rw [← hq_def] at h
        omega
      rw [hnq]
      have hsq : (3*q+2)^2 = (9*q^2 + 12*q + 3) + 1 := by ring
      have hsub : (3*q+2)^2 - 1 = 3*(3*q^2 + 4*q + 1) := by
        rw [hsq]; omega
      have hdiv : (3*(3*q^2 + 4*q + 1)) / 3 = 3*q^2 + 4*q + 1 := by simp
      rw [hsub, hdiv, hsq]
      ring

/-- Bundled statement `ECDLP.R901J0.H3`: universal monic degree-`n^2`
`mu_6`-Lattes descent plus exact numerator/denominator leading data. -/
theorem H3 :
    (∀ (R : Type*) [CommRing R] (b : R) (n : ℕ), 1 ≤ n →
      X ^ (delta3 n) * phiPoly b n = X * (lattesH b n).comp (X ^ 3) ∧
      X ^ (delta3 n) * psiSqPoly b n = (lattesD b n).comp (X ^ 3)) ∧
    (∀ (b : ℚ) (n : ℕ), 1 ≤ n →
      (lattesH b n).leadingCoeff = 1 ∧
      (lattesD b n).leadingCoeff = (n : ℚ)^2 ∧
      (if n % 3 = 0 then 3 * (lattesH b n).natDegree
        else 1 + 3 * (lattesH b n).natDegree) = n^2) := by
  refine ⟨?_, ?_⟩
  · intro R _ b n hn
    exact ⟨phi_descent (R := R) b n hn, psiSq_descent (R := R) b n hn⟩
  · intro b n hn
    exact ⟨lattesH_leadingCoeff b hn, lattesD_leadingCoeff b hn,
      lattes_numerator_degree b hn⟩

end H3Main

end ECDLP.R901J0
