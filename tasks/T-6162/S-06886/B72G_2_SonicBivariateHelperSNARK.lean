import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Ring

namespace B72G_2

open Finset

def rPoly {F : Type*} [CommRing F] (n : ℕ) (a b c : ℕ → F) (X Xi Y Yi : F) : F :=
  ∑ i ∈ Finset.range n,
    (a i * X ^ (i + 1) * Y ^ (i + 1) +
     b i * Xi ^ (i + 1) * Yi ^ (i + 1) +
     c i * Xi ^ (i + 1 + n) * Yi ^ (i + 1 + n))

def uWire {F : Type*} [CommRing F] (n Q : ℕ) (u : ℕ → ℕ → F) (Y : F) (i : ℕ) : F :=
  ∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * u q i

def vWire {F : Type*} [CommRing F] (n Q : ℕ) (v : ℕ → ℕ → F) (Y : F) (i : ℕ) : F :=
  ∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * v q i

def wWire {F : Type*} [CommRing F] (n Q : ℕ) (w : ℕ → ℕ → F) (Y Yi : F) (i : ℕ) : F :=
  -Y ^ (i + 1) - Yi ^ (i + 1) + ∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * w q i

def kPoly {F : Type*} [CommRing F] (n Q : ℕ) (k : ℕ → F) (Y : F) : F :=
  ∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * k q

def sonicConstTermX0 {F : Type*} [CommRing F] (n Q : ℕ)
    (a b c : ℕ → F) (u v w : ℕ → ℕ → F) (k : ℕ → F) (Y Yi : F) : F :=
  (∑ i ∈ Finset.range n,
    (a i * (b i * Yi ^ (i + 1) + uWire n Q u Y i) +
     b i * (a i * Y ^ (i + 1) + vWire n Q v Y i) +
     c i * wWire n Q w Y Yi i)) - kPoly n Q k Y

private theorem sum_range_comm {F : Type*} [CommRing F] (n Q : ℕ) (f : ℕ → ℕ → F) :
    (∑ i ∈ Finset.range n, ∑ q ∈ Finset.range Q, f i q) =
      ∑ q ∈ Finset.range Q, ∑ i ∈ Finset.range n, f i q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_range_succ]

/-- `Sonic` (Maller-Bowe-Kohlweiss-Meiklejohn, CCS 2019) Exact Bivariate Shift Identity,
    Arbitrary-`(n, Q)` `X^0` Constant-Term Decomposition, Satisfiability Vanishing & Bilinear Pairing Checks. -/
theorem sonic_bivariate_helper_snark
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2)
    (h1_sub : ∀ (a b : F) (P : G1), smul1 (a - b) P = smul1 a P - smul1 b P)
    (h2_sub : ∀ (a b : F) (Q : G2), smul2 (a - b) Q = smul2 a Q - smul2 b Q)
    (e : G1 → G2 → GT)
    (hbilin : ∀ (a b : F) (P : G1) (Q : G2), e (smul1 (a * b) P) Q = e (smul1 a P) (smul2 b Q)) :
    (∀ (n : ℕ) (a b c : ℕ → F) (X Xi Y Yi : F),
      rPoly n a b c X Xi Y Yi = rPoly n a b c (X * Y) (Xi * Yi) 1 1) ∧
    (∀ (n Q : ℕ) (a b c : ℕ → F) (u v w : ℕ → ℕ → F) (k : ℕ → F) (Y Yi : F),
      sonicConstTermX0 n Q a b c u v w k Y Yi =
        (∑ i ∈ Finset.range n, (a i * b i - c i) * (Y ^ (i + 1) + Yi ^ (i + 1))) +
        ∑ q ∈ Finset.range Q,
          Y ^ (q + 1 + n) *
            ((∑ i ∈ Finset.range n, (u q i * a i + v q i * b i + w q i * c i)) - k q)) ∧
    (∀ (n Q : ℕ) (a b c : ℕ → F) (u v w : ℕ → ℕ → F) (k : ℕ → F) (Y Yi : F),
      (∀ i < n, a i * b i = c i) →
      (∀ q < Q, ∑ i ∈ Finset.range n, (u q i * a i + v q i * b i + w q i * c i) = k q) →
      sonicConstTermX0 n Q a b c u v w k Y Yi = 0) ∧
    (∀ (τ z y r_tau t_tau r_zy r_z1 s_zy k_y w_zy w_z1 w_t : F) (P : G1) (Q : G2),
      r_tau - r_zy = w_zy * (τ - z * y) →
      r_tau - r_z1 = w_z1 * (τ - z) →
      t_tau - (r_z1 * (r_zy + s_zy) - k_y) = w_t * (τ - z) →
      e (smul1 r_tau P - smul1 r_zy P) Q = e (smul1 w_zy P) (smul2 τ Q - smul2 (z * y) Q) ∧
      e (smul1 r_tau P - smul1 r_z1 P) Q = e (smul1 w_z1 P) (smul2 τ Q - smul2 z Q) ∧
      e (smul1 t_tau P - smul1 (r_z1 * (r_zy + s_zy) - k_y) P) Q =
        e (smul1 w_t P) (smul2 τ Q - smul2 z Q)) := by
  have hshift : ∀ (n : ℕ) (a b c : ℕ → F) (X Xi Y Yi : F),
      rPoly n a b c X Xi Y Yi = rPoly n a b c (X * Y) (Xi * Yi) 1 1 := by
    intro n a b c X Xi Y Yi
    unfold rPoly
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, mul_pow, mul_pow, one_pow, one_pow]; ring
  have hdecomp : ∀ (n Q : ℕ) (a b c : ℕ → F) (u v w : ℕ → ℕ → F) (k : ℕ → F) (Y Yi : F),
      sonicConstTermX0 n Q a b c u v w k Y Yi =
        (∑ i ∈ Finset.range n, (a i * b i - c i) * (Y ^ (i + 1) + Yi ^ (i + 1))) +
        ∑ q ∈ Finset.range Q,
          Y ^ (q + 1 + n) *
            ((∑ i ∈ Finset.range n, (u q i * a i + v q i * b i + w q i * c i)) - k q) := by
    intro n Q a b c u v w k Y Yi
    unfold sonicConstTermX0 uWire vWire wWire kPoly
    have hsplit :
        (∑ i ∈ Finset.range n,
          (a i * (b i * Yi ^ (i + 1) + ∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * u q i) +
           b i * (a i * Y ^ (i + 1) + ∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * v q i) +
           c i * (-Y ^ (i + 1) - Yi ^ (i + 1) + ∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * w q i))) =
        (∑ i ∈ Finset.range n, (a i * b i - c i) * (Y ^ (i + 1) + Yi ^ (i + 1))) +
        ∑ i ∈ Finset.range n, ∑ q ∈ Finset.range Q,
          Y ^ (q + 1 + n) * (u q i * a i + v q i * b i + w q i * c i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hlin :
          a i * (∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * u q i) +
          b i * (∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * v q i) +
          c i * (∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * w q i) =
          ∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * (u q i * a i + v q i * b i + w q i * c i) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => by ring
      calc a i * (b i * Yi ^ (i + 1) + ∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * u q i) +
            b i * (a i * Y ^ (i + 1) + ∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * v q i) +
            c i * (-Y ^ (i + 1) - Yi ^ (i + 1) + ∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * w q i)
          = (a i * b i - c i) * (Y ^ (i + 1) + Yi ^ (i + 1)) +
            (a i * (∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * u q i) +
             b i * (∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * v q i) +
             c i * (∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * w q i)) := by ring
        _ = (a i * b i - c i) * (Y ^ (i + 1) + Yi ^ (i + 1)) +
            ∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * (u q i * a i + v q i * b i + w q i * c i) := by rw [hlin]
    rw [hsplit, sum_range_comm]
    have hq_sub :
        (∑ q ∈ Finset.range Q, ∑ i ∈ Finset.range n,
            Y ^ (q + 1 + n) * (u q i * a i + v q i * b i + w q i * c i)) -
          (∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * k q) =
        ∑ q ∈ Finset.range Q,
          Y ^ (q + 1 + n) *
            ((∑ i ∈ Finset.range n, (u q i * a i + v q i * b i + w q i * c i)) - k q) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.mul_sum]; ring
    calc ((∑ i ∈ Finset.range n, (a i * b i - c i) * (Y ^ (i + 1) + Yi ^ (i + 1))) +
          ∑ q ∈ Finset.range Q, ∑ i ∈ Finset.range n,
            Y ^ (q + 1 + n) * (u q i * a i + v q i * b i + w q i * c i)) -
          (∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * k q)
        = (∑ i ∈ Finset.range n, (a i * b i - c i) * (Y ^ (i + 1) + Yi ^ (i + 1))) +
          ((∑ q ∈ Finset.range Q, ∑ i ∈ Finset.range n,
            Y ^ (q + 1 + n) * (u q i * a i + v q i * b i + w q i * c i)) -
           (∑ q ∈ Finset.range Q, Y ^ (q + 1 + n) * k q)) := by ring
      _ = _ := by rw [hq_sub]
  have hvanish : ∀ (n Q : ℕ) (a b c : ℕ → F) (u v w : ℕ → ℕ → F) (k : ℕ → F) (Y Yi : F),
      (∀ i < n, a i * b i = c i) →
      (∀ q < Q, ∑ i ∈ Finset.range n, (u q i * a i + v q i * b i + w q i * c i) = k q) →
      sonicConstTermX0 n Q a b c u v w k Y Yi = 0 := by
    intro n Q a b c u v w k Y Yi hmul hlin
    rw [hdecomp]
    have h1 : ∑ i ∈ Finset.range n, (a i * b i - c i) * (Y ^ (i + 1) + Yi ^ (i + 1)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hmul i (Finset.mem_range.mp hi), sub_self, zero_mul]
    have h2 : ∑ q ∈ Finset.range Q,
        Y ^ (q + 1 + n) *
          ((∑ i ∈ Finset.range n, (u q i * a i + v q i * b i + w q i * c i)) - k q) = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [hlin q (Finset.mem_range.mp hq), sub_self, mul_zero]
    rw [h1, h2, add_zero]
  have hpair : ∀ (τ z y r_tau t_tau r_zy r_z1 s_zy k_y w_zy w_z1 w_t : F) (P : G1) (Q : G2),
      r_tau - r_zy = w_zy * (τ - z * y) →
      r_tau - r_z1 = w_z1 * (τ - z) →
      t_tau - (r_z1 * (r_zy + s_zy) - k_y) = w_t * (τ - z) →
      e (smul1 r_tau P - smul1 r_zy P) Q = e (smul1 w_zy P) (smul2 τ Q - smul2 (z * y) Q) ∧
      e (smul1 r_tau P - smul1 r_z1 P) Q = e (smul1 w_z1 P) (smul2 τ Q - smul2 z Q) ∧
      e (smul1 t_tau P - smul1 (r_z1 * (r_zy + s_zy) - k_y) P) Q =
        e (smul1 w_t P) (smul2 τ Q - smul2 z Q) := by
    intro τ z y r_tau t_tau r_zy r_z1 s_zy k_y w_zy w_z1 w_t P Q h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · rw [← h1_sub, h1, hbilin, h2_sub]
    · rw [← h1_sub, h2, hbilin, h2_sub]
    · rw [← h1_sub, h3, hbilin, h2_sub]
  exact ⟨hshift, hdecomp, hvanish, hpair⟩

end B72G_2
