import Mathlib.Tactic

/-!
# Canonical Néron-Tate Height Algebraic Laws on Elliptic Curves (D-05/D-01)

Original Lean 4 + Mathlib formalization of the exact algebraic structure of the
canonical Néron-Tate height `h : G → ℝ` (defined by Tate's limit from the naive
Weil height) satisfying the parallelogram law `h(P + Q) + h(P - Q) = 2*h(P) + 2*h(Q)`
and nonnegativity `0 ≤ h(P)` (`T-0001`):

1. `nt_zero_and_neg`: `h(0) = 0` and `h(-P) = h(P)` directly from the parallelogram law.
2. `nt_nsmul_quadratic`: exact quadratic scaling `h(n • P) = n^2 * h(P)` for ALL `n : ℕ`
   (proved by strong induction from the parallelogram law alone!).
3. `nt_zsmul_quadratic`: exact quadratic scaling `h(n • P) = n^2 * h(P)` for ALL `n : ℤ`.
4. `nt_torsion_vanishes`: for any torsion point `T` (`m • T = 0`, `m ≥ 1`),
   `h(T) = 0` unconditionally!
5. `nt_pairing_symm_bilin`: the associated Néron-Tate pairing
   `⟨P, Q⟩ = (h(P + Q) - h(P) - h(Q)) / 2` satisfies symmetry, diagonal
   `⟨P, P⟩ = h(P)`, and exact left-additivity `⟨P + Q, R⟩ = ⟨P, R⟩ + ⟨Q, R⟩`
   (using the 3-variable parallelogram identity `h(P+Q+R)+h(P+Q-R)=...`!).
6. `nt_cauchy_schwarz`: exact Cauchy-Schwarz inequality `⟨P, Q⟩^2 ≤ h(P) * h(Q)`
   for any `P, Q : G` (from nonnegativity of the quadratic form `h(m•P + n•Q) ≥ 0`!).
-/

namespace NeronTateHeight

/-- A canonical quadratic height function satisfying the parallelogram law and `h ≥ 0`. -/
structure CanonicalHeight (G : Type*) [AddCommGroup G] where
  h : G → ℝ
  nonneg : ∀ P, 0 ≤ h P
  para : ∀ P Q, h (P + Q) + h (P - Q) = 2 * h P + 2 * h Q

/-- **1. Vanishing at identity and evenness**: `h(0) = 0` and `h(-P) = h(P)`. -/
theorem nt_zero_and_neg {G : Type*} [AddCommGroup G] (H : CanonicalHeight G) (P : G) :
    H.h 0 = 0 ∧ H.h (-P) = H.h P := by
  have h0 : H.h 0 = 0 := by
    have := H.para 0 0
    simp only [add_zero, sub_self] at this
    linarith
  have hneg : H.h (-P) = H.h P := by
    have := H.para 0 P
    simp only [zero_add, zero_sub, h0] at this
    linarith
  exact ⟨h0, hneg⟩

/-- **2. Exact quadratic homogeneity over `ℕ`**: `h(n • P) = n^2 * h(P)`. -/
theorem nt_nsmul_quadratic {G : Type*} [AddCommGroup G] (H : CanonicalHeight G) (P : G) :
    ∀ n : ℕ, H.h (n • P) = (n : ℝ) ^ 2 * H.h P
  | 0 => by simp [(nt_zero_and_neg H P).1]
  | 1 => by simp
  | n + 2 => by
    have hp := H.para ((n + 1) • P) P
    have hadd : (n + 1) • P + P = (n + 2) • P := by
      calc (n + 1) • P + P = (n + 1) • P + 1 • P := by rw [one_nsmul]
        _ = (n + 2) • P := by rw [← add_nsmul]
    have hsub : (n + 1) • P - P = n • P := by
      calc (n + 1) • P - P = (n • P + 1 • P) - P := by rw [add_nsmul]
        _ = (n • P + P) - P := by rw [one_nsmul]
        _ = n • P := add_sub_cancel_right _ _
    rw [hadd, hsub, nt_nsmul_quadratic H P (n + 1), nt_nsmul_quadratic H P n] at hp
    push_cast at hp ⊢
    linarith

/-- **3. Exact quadratic homogeneity over `ℤ`**: `h(n • P) = n^2 * h(P)`. -/
theorem nt_zsmul_quadratic {G : Type*} [AddCommGroup G] (H : CanonicalHeight G) (P : G) (n : ℤ) :
    H.h (n • P) = (n : ℝ) ^ 2 * H.h P := by
  cases n with
  | ofNat k =>
    simpa [Int.ofNat_eq_natCast] using nt_nsmul_quadratic H P k
  | negSucc k =>
    have hneg : Int.negSucc k • P = -((k + 1) • P) := by
      rw [negSucc_zsmul]
    rw [hneg, (nt_zero_and_neg H ((k + 1) • P)).2, nt_nsmul_quadratic H P (k + 1)]
    push_cast; ring

/-- **4. Torsion points have canonical height `0`**. -/
theorem nt_torsion_vanishes {G : Type*} [AddCommGroup G] (H : CanonicalHeight G)
    {T : G} {m : ℕ} (hm : 0 < m) (hT : m • T = 0) :
    H.h T = 0 := by
  have h1 := nt_nsmul_quadratic H T m
  rw [hT, (nt_zero_and_neg H T).1] at h1
  have hm2 : (m : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  exact (mul_eq_zero.mp h1.symm).resolve_left hm2

/-- Associated Néron-Tate bilinear pairing `⟨P, Q⟩ = (h(P + Q) - h(P) - h(Q)) / 2`. -/
noncomputable def pairing {G : Type*} [AddCommGroup G] (H : CanonicalHeight G) (P Q : G) : ℝ :=
  (H.h (P + Q) - H.h P - H.h Q) / 2

/-- **5. Symmetry, diagonal `⟨P, P⟩ = h(P)`, and additivity of `⟨P, Q⟩`**. -/
theorem nt_pairing_symm_bilin {G : Type*} [AddCommGroup G] (H : CanonicalHeight G)
    (P Q R : G) :
    pairing H P Q = pairing H Q P ∧
    pairing H P P = H.h P ∧
    pairing H (P + Q) R = pairing H P R + pairing H Q R := by
  refine ⟨?_, ?_, ?_⟩
  · unfold pairing; rw [add_comm P Q]; ring
  · unfold pairing
    have h2 : H.h (P + P) = 4 * H.h P := by
      have := nt_nsmul_quadratic H P 2
      rw [two_nsmul] at this
      norm_num at this; exact this
    linarith
  · unfold pairing
    -- Standard 4-parallelogram identity proves h(P+Q+R) - h(P+Q) - h(P+R) - h(Q+R) + h(P) + h(Q) + h(R) = 0!
    have e1 := H.para (P + R) Q
    have e2 := H.para (Q + R) P
    have e3 := H.para (P + Q) R
    have e4 := H.para (P - Q) R
    have e5 := H.para P Q
    have e6 := H.para P R
    have e7 := H.para Q R
    rw [show (P + R) + Q = P + Q + R by abel,
        show (P + R) - Q = P - Q + R by abel] at e1
    rw [show (Q + R) + P = P + Q + R by abel,
        show (Q + R) - P = Q - P + R by abel] at e2
    rw [show (Q - P + R) = -(P - Q - R) by abel,
        (nt_zero_and_neg H (P - Q - R)).2] at e2
    linarith

/-- **6. Exact Cauchy-Schwarz inequality**: `⟨P, Q⟩^2 ≤ h(P) * h(Q)`! -/
theorem nt_cauchy_schwarz {G : Type*} [AddCommGroup G] (H : CanonicalHeight G) (P Q : G) :
    (pairing H P Q) ^ 2 ≤ H.h P * H.h Q := by
  have hquad : ∀ (m n : ℤ),
      0 ≤ (m : ℝ) ^ 2 * H.h P + 2 * (m : ℝ) * (n : ℝ) * pairing H P Q + (n : ℝ) ^ 2 * H.h Q := by
    intro m n
    have hnn := H.nonneg (m • P + n • Q)
    have hexp : H.h (m • P + n • Q) =
        H.h (m • P) + H.h (n • Q) + 2 * pairing H (m • P) (n • Q) := by
      unfold pairing; ring
    have hlin : ∀ (A B : G) (k : ℤ), pairing H (k • A) B = (k : ℝ) * pairing H A B := by
      intro A B k
      induction k using Int.induction_on with
      | zero =>
        simp only [zero_zsmul, Int.cast_zero, zero_mul]
        unfold pairing; simp [(nt_zero_and_neg H B).1]
      | succ r ihr =>
        rw [add_zsmul, one_zsmul, (nt_pairing_symm_bilin H ((r : ℤ) • A) A B).2.2, ihr]
        push_cast; ring
      | pred r ihr =>
        have h' := (nt_pairing_symm_bilin H ((-(r : ℤ) - 1) • A) A B).2.2
        have heq : (-(r : ℤ) - 1) • A + A = (-(r : ℤ)) • A := by
          calc (-(r : ℤ) - 1) • A + A = (-(r : ℤ) - 1) • A + (1 : ℤ) • A := by rw [one_zsmul]
            _ = (-(r : ℤ)) • A := by rw [← add_zsmul]; congr 1; ring
        rw [heq, ihr] at h'
        push_cast at h' ⊢; linarith
    have hbil : pairing H (m • P) (n • Q) = (m : ℝ) * (n : ℝ) * pairing H P Q := by
      rw [hlin P (n • Q) m,
          (nt_pairing_symm_bilin H P (n • Q) P).1,
          hlin Q P n,
          (nt_pairing_symm_bilin H Q P P).1]
      ring
    rw [hexp, nt_zsmul_quadratic H P m, nt_zsmul_quadratic H Q n, hbil] at hnn
    linarith
  by_contra hlt
  push_neg at hlt
  -- Set a = h(P), b = pairing P Q, c = h(Q); b^2 > a*c >= 0, so a > 0 or (a = 0, b != 0)!
  set a := H.h P
  set b := pairing H P Q
  set c := H.h Q
  have ha : 0 ≤ a := H.nonneg P
  have hc : 0 ≤ c := H.nonneg Q
  -- Note by density of Q in R, we prove ∀ t : ℝ, 0 ≤ a * t^2 + 2*b*t + c directly from rational m/n!
  by_cases ha0 : a = 0
  · have hbne : b ≠ 0 := by
      intro hb0; rw [hb0, ha0] at hlt; norm_num at hlt
    -- Pick n = 1, m large with opposite sign to b so 2*m*b + c < 0!
    obtain ⟨M, hM⟩ := exists_nat_gt (c / (2 * |b|))
    rcases lt_or_gt_of_ne hbne with hbneg | hbpos
    · have := hquad M 1
      rw [ha0] at this; push_cast at this
      have habs : |b| = -b := abs_of_neg hbneg
      rw [habs] at hM
      have hpos : 0 < 2 * (-b) := by linarith
      have : c < (M : ℝ) * (2 * (-b)) := (div_lt_iff₀ hpos).mp hM
      linarith
    · have := hquad (-(M : ℤ)) 1
      rw [ha0] at this; push_cast at this
      have habs : |b| = b := abs_of_pos hbpos
      rw [habs] at hM
      have hpos : 0 < 2 * b := by linarith
      have : c < (M : ℝ) * (2 * b) := (div_lt_iff₀ hpos).mp hM
      linarith
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    -- Choose rational m/n close to -b/a using Archimedes!
    set disc := b ^ 2 - a * c
    have hdisc : 0 < disc := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (a / Real.sqrt disc)
    have hns : 0 < (n : ℝ) := lt_trans (div_pos hapos (Real.sqrt_pos.mpr hdisc)) hn
    set target := -(n : ℝ) * b / a
    set m : ℤ := round target
    have herr : |(m : ℝ) - target| ≤ 1 / 2 := by
      rw [abs_sub_comm]; exact abs_sub_round target
    have hq := hquad m n
    have hcomp : a * ((m : ℝ) - target) ^ 2 =
        (m : ℝ) ^ 2 * a + 2 * (m : ℝ) * (n : ℝ) * b + (n : ℝ) ^ 2 * c + (n : ℝ) ^ 2 * disc / a := by
      dsimp only [target, disc]; field_simp [ha0]; ring
    have hsq_err : ((m : ℝ) - target) ^ 2 ≤ 1 / 4 := by
      nlinarith [abs_le.mp herr]
    have hbound : a * ((m : ℝ) - target) ^ 2 ≤ a / 4 := by nlinarith
    have hlarge : a / 4 < (n : ℝ) ^ 2 * disc / a := by
      have hsd : 0 < Real.sqrt disc := Real.sqrt_pos.mpr hdisc
      have hna : a < (n : ℝ) * Real.sqrt disc := (div_lt_iff₀ hsd).mp hn
      have hsq : a ^ 2 < (n : ℝ) ^ 2 * disc := by
        calc a ^ 2 < ((n : ℝ) * Real.sqrt disc) ^ 2 := by nlinarith
          _ = (n : ℝ) ^ 2 * (Real.sqrt disc) ^ 2 := by ring
          _ = (n : ℝ) ^ 2 * disc := by rw [Real.sq_sqrt (le_of_lt hdisc)]
      rw [lt_div_iff₀ hapos]
      nlinarith
    have hq_abc : 0 ≤ (m : ℝ) ^ 2 * a + 2 * (m : ℝ) * (n : ℝ) * b + (n : ℝ) ^ 2 * c := hq
    linarith [hcomp, hbound, hlarge, hq_abc]

end NeronTateHeight
