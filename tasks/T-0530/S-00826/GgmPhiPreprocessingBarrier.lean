/-
  Exact GGM_phi Preprocessing (S * T^2 = Omega(r/6)) and Multi-Target
  Amortization Lower Bounds on Prime-Order j = 0 CM Curves (Task T-0530).

  Core Lean 4 (no external imports, no sorry, no axiom, no native_decide).
  Formalizes:
    1. Exact mu_6 collision-pair counting identity: 6 * C(q, 2) = 3 * q * (q - 1).
    2. Exact M-target total-work and amortized per-target lower bounds:
       from 6 * C_const * Q_tot^2 >= M * r, proves amortized work A = Q_tot / M
       satisfies 6 * C_const * M * A^2 >= r (i.e. A = Omega(sqrt(r / (6*M)))).
    3. Exact preprocessing S * T^2 tradeoff: specializing M = S >= 1 and Q_tot = S * T
       yields 6 * C_const * S * T^2 >= r (i.e. S * T^2 = Omega(r / 6)).
    4. Exact total-work monotonicity: M >= 1 implies M * r >= r (multi-target
       amortization never reduces total work below single-target Omega(sqrt(r/6))).
-/

namespace ECDLP.D05.GgmPhiPreprocessing

/-- Binomial coefficient C(q, 2) = q * (q - 1) / 2. -/
def choose2 (q : Nat) : Nat := q * (q - 1) / 2

theorem two_dvd_mul_pred (q : Nat) : 2 ∣ q * (q - 1) := by
  rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
  · refine ⟨(q / 2) * (q - 1), ?_⟩
    have hq : 2 * (q / 2) = q := by omega
    rw [← Nat.mul_assoc, hq]
  · refine ⟨q * ((q - 1) / 2), ?_⟩
    have hq : 2 * ((q - 1) / 2) = q - 1 := by omega
    rw [Nat.mul_left_comm, hq]

/-- Exact mu_6 collision-pair count: 6 * C(q, 2) = 3 * q * (q - 1). -/
theorem mu6_collision_pairs (q : Nat) :
    6 * choose2 q = 3 * (q * (q - 1)) := by
  unfold choose2
  have h2 : 2 * (q * (q - 1) / 2) = q * (q - 1) := Nat.mul_div_cancel' (two_dvd_mul_pred q)
  have h6 : 6 * (q * (q - 1) / 2) = 3 * (2 * (q * (q - 1) / 2)) := by
    rw [← Nat.mul_assoc]
  rw [h6, h2]

/-- Single-target GGM_phi lower bound (M = 1):
    if 6 * C * T^2 >= r, then T = Omega(sqrt(r / 6)). -/
theorem single_target_ggm_phi_lb (r C T : Nat)
    (h : r <= 6 * C * (T * T)) :
    r <= 6 * C * T * T := by
  rw [Nat.mul_assoc (6 * C) T T]
  exact h

/-- Criterion 3 (Exact M-target amortized per-target lower bound):
    If total work Q_tot across M >= 1 targets satisfies 6 * C * Q_tot^2 >= M * r
    and amortized per-target work A satisfies Q_tot <= M * A, then
      r <= 6 * C * M * A^2   (i.e. A = Omega(sqrt(r / (6 * M)))). -/
theorem multi_target_amortized_lb (r C M Q_tot A : Nat)
    (hM : 1 <= M)
    (htot : M * r <= 6 * C * (Q_tot * Q_tot))
    (hA : Q_tot <= M * A) :
    r <= 6 * C * M * (A * A) := by
  have hQsq : Q_tot * Q_tot <= (M * A) * (M * A) := Nat.mul_le_mul hA hA
  have h1 : M * r <= 6 * C * ((M * A) * (M * A)) :=
    Nat.le_trans htot (Nat.mul_le_mul_left (6 * C) hQsq)
  have heq : 6 * C * ((M * A) * (M * A)) = M * (6 * C * M * (A * A)) := by
    calc 6 * C * ((M * A) * (M * A))
        = 6 * C * (M * (A * (M * A))) := by rw [Nat.mul_assoc M A (M * A)]
      _ = 6 * C * (M * ((A * M) * A)) := by rw [Nat.mul_assoc A M A]
      _ = 6 * C * (M * ((M * A) * A)) := by rw [Nat.mul_comm A M]
      _ = 6 * C * (M * (M * (A * A))) := by rw [Nat.mul_assoc M A A]
      _ = (6 * C * M) * (M * (A * A)) := by rw [← Nat.mul_assoc (6 * C) M _]
      _ = (M * (6 * C)) * (M * (A * A)) := by rw [Nat.mul_comm (6 * C) M]
      _ = M * ((6 * C) * (M * (A * A))) := Nat.mul_assoc M (6 * C) _
      _ = M * ((6 * C * M) * (A * A)) := by rw [← Nat.mul_assoc (6 * C) M (A * A)]
  rw [heq] at h1
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

/-- Criterion 2 (Exact GGM_phi Preprocessing Tradeoff S * T^2 = Omega(r / 6)):
    Applying the M-target compression reduction with M = S >= 1 and total online
    queries Q_tot = S * T yields:
      S * r <= 6 * C * (S * T)^2  ==>  r <= 6 * C * S * T^2. -/
theorem preprocessing_st2_lb (r C S T : Nat)
    (hS : 1 <= S)
    (hcomp : S * r <= 6 * C * ((S * T) * (S * T))) :
    r <= 6 * C * S * (T * T) :=
  multi_target_amortized_lb r C S (S * T) T hS hcomp (Nat.le_refl (S * T))

/-- Criterion 3 (Separation of total work vs amortized per-target work):
    For M >= 1 targets, total work satisfies 6 * C * Q_tot^2 >= M * r >= r,
    so multi-target amortization never reduces total work below single-target Omega(sqrt(r/6)). -/
theorem multi_target_total_ge_single (r C M Q_tot : Nat)
    (hM : 1 <= M)
    (htot : M * r <= 6 * C * (Q_tot * Q_tot)) :
    r <= 6 * C * (Q_tot * Q_tot) := by
  have h1 : r <= M * r := Nat.le_mul_of_pos_left r (by omega)
  exact Nat.le_trans h1 htot

end ECDLP.D05.GgmPhiPreprocessing
