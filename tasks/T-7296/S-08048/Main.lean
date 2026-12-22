import Mathlib

namespace ECDLP.R321

/-- H1: Anomalous trace characterization and p-adic formal-group linearization identity. -/
theorem H1 (p t a b : ℤ) :
    (p + 1 - t = p ↔ t = 1) ∧
    (1 + a * p) * (1 + b * p) - (1 + (a + b) * p) = a * b * p ^ 2 := by
  constructor
  · constructor
    · intro h; omega
    · intro h; subst h; ring
  · ring

/-- H2: Non-anomalous Hasse barrier: for p >= 7 and t^2 <= 4*p, p | (p + 1 - t) implies t = 1. -/
theorem H2 (p t : ℤ) (hp : 7 ≤ p) (ht : t ^ 2 ≤ 4 * p) (hdvd : p ∣ (p + 1 - t)) :
    t = 1 := by
  have hsq : (t - 1) ^ 2 < p ^ 2 := by
    nlinarith [sq_nonneg (t + 2)]
  rcases hdvd with ⟨k, hk⟩
  have hsub : t - 1 = p * (1 - k) := by
    linarith
  have hmul : (t - 1) ^ 2 = p ^ 2 * (1 - k) ^ 2 := by
    rw [hsub]
    ring
  have hp2 : 0 < p ^ 2 := by
    nlinarith
  have hk0 : 1 - k = 0 := by
    by_contra hne
    have hge1 : 1 ≤ (1 - k) ^ 2 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 1 - k ≤ -1 := by omega
        nlinarith [sq_nonneg (1 - k + 1)]
      · have hge : 1 ≤ 1 - k := by omega
        nlinarith [sq_nonneg (1 - k - 1)]
    have hcontra : p ^ 2 ≤ (t - 1) ^ 2 := by
      rw [hmul]
      nlinarith
    linarith
  nlinarith [hsub, hk0]

/-- H3: Exact anomalous classification equivalence for p >= 7 and t^2 <= 4*p:
    p | (p + 1 - t) <-> p + 1 - t = p <-> t = 1. -/
theorem H3 (p t : ℤ) (hp : 7 ≤ p) (ht : t ^ 2 ≤ 4 * p) :
    (p ∣ (p + 1 - t) ↔ p + 1 - t = p) ∧ (p + 1 - t = p ↔ t = 1) := by
  have h1 := (H1 p t 0 0).1
  refine ⟨?_, h1⟩
  constructor
  · intro hdvd
    exact h1.mpr (H2 p t hp ht hdvd)
  · intro heq
    rw [heq]

/-- Direct biconditional corollary of H3: p | (p + 1 - t) <-> t = 1. -/
theorem H3_dvd_iff_trace_one (p t : ℤ) (hp : 7 ≤ p) (ht : t ^ 2 ≤ 4 * p) :
    p ∣ (p + 1 - t) ↔ t = 1 :=
  (H3 p t hp ht).1.trans (H3 p t hp ht).2

/-- Contrapositive barrier: if p >= 7, t^2 <= 4*p, and t != 1, then p does not divide p + 1 - t. -/
theorem H3_non_anomalous_barrier (p t : ℤ) (hp : 7 ≤ p) (ht : t ^ 2 ≤ 4 * p) (hne : t ≠ 1) :
    ¬ (p ∣ (p + 1 - t)) := by
  intro hdvd
  exact hne ((H3_dvd_iff_trace_one p t hp ht).mp hdvd)

/-- Inductive p-adic linearization mod p^2: (1 + a*p)^k == 1 + k*a*p (mod p^2). -/
theorem pow_linearization (p a : ℤ) (k : ℕ) :
    p ^ 2 ∣ ((1 + a * p) ^ k - (1 + (k : ℤ) * a * p)) := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ n ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨q * (1 + a * p) + (n : ℤ) * a ^ 2, ?_⟩
    have hstep : (1 + a * p) ^ (n + 1) = (1 + a * p) ^ n * (1 + a * p) := pow_succ (1 + a * p) n
    have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := Nat.cast_succ n
    rw [hstep, hcast]
    linear_combination (1 + a * p) * hq

/-- Smart formal-group slope ratio extraction: p^2 | (p*v - k*(p*u)) with p != 0 implies p | (v - k*u). -/
theorem smart_ratio_congruence (p u v k : ℤ) (hp : p ≠ 0)
    (hdiv : p ^ 2 ∣ (p * v - k * (p * u))) :
    p ∣ (v - k * u) := by
  rcases hdiv with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have heq : p * (v - k * u) = p * (p * m) := by
    linear_combination hm
  exact mul_left_cancel₀ hp heq

/-- Full R960 synthesis theorem assembling H1, H2, and H3:
    exact anomalous classification p | N <-> N = p <-> t = 1 (with N = p + 1 - t, p >= 7, t^2 <= 4*p)
    combined with p-adic formal-group linearization. -/
theorem main (p t a b : ℤ) (hp : 7 ≤ p) (ht : t ^ 2 ≤ 4 * p) :
    ((p ∣ (p + 1 - t) ↔ p + 1 - t = p) ∧ (p + 1 - t = p ↔ t = 1)) ∧
    ((1 + a * p) * (1 + b * p) - (1 + (a + b) * p) = a * b * p ^ 2) :=
  ⟨H3 p t hp ht, (H1 p t a b).2⟩

end ECDLP.R321
