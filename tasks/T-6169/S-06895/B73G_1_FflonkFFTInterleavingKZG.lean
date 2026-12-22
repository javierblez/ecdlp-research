import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Ring

namespace B73G_1

open Finset

def combinePoly {F : Type*} [CommRing F] (t : ℕ) (f : ℕ → F → F) (x : F) : F :=
  ∑ j ∈ Finset.range t, x ^ j * f j (x ^ t)

def interpPoly {F : Type*} [CommRing F] (t : ℕ) (v : ℕ → F) (x : F) : F :=
  ∑ j ∈ Finset.range t, x ^ j * v j

private theorem sum_range_comm {F : Type*} [CommRing F] (a b : ℕ) (g : ℕ → ℕ → F) :
    (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, g i j) =
      ∑ j ∈ Finset.range b, ∑ i ∈ Finset.range a, g i j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range_succ]

private theorem geom_sum_mul {F : Type*} [CommRing F] (t : ℕ) (r : F) :
    (r - 1) * ∑ k ∈ Finset.range t, r ^ k = r ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

/-- `Fflonk` (Gabizon-Williamson, 2021) Roots-of-Unity Multi-Polynomial FFT Interleaving,
    Arbitrary-`t` Inverse DFT Recovery, Coset Vanishing & Single-Pairing Combined KZG Check. -/
theorem fflonk_fft_interleaving_kzg
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2)
    (h1_sub : ∀ (a b : F) (P : G1), smul1 (a - b) P = smul1 a P - smul1 b P)
    (h2_sub : ∀ (a b : F) (Q : G2), smul2 (a - b) Q = smul2 a Q - smul2 b Q)
    (e : G1 → G2 → GT)
    (hbilin : ∀ (a b : F) (P : G1) (Q : G2), e (smul1 (a * b) P) Q = e (smul1 a P) (smul2 b Q)) :
    (∀ (t : ℕ) (r : F), (r - 1) * ∑ k ∈ Finset.range t, r ^ k = r ^ t - 1) ∧
    (∀ (t : ℕ) (f : ℕ → F → F) (ω z ζ : F),
      ω ^ t = 1 → z ^ t = ζ →
      ∀ k : ℕ, combinePoly t f (ω ^ k * z) = ∑ j ∈ Finset.range t, (ω ^ k * z) ^ j * f j ζ) ∧
    (∀ (t : ℕ) (f : ℕ → F → F) (ω z ζ : F),
      ω ^ t = 1 →
      (∀ d : ℕ, 0 < d → d < t → ∑ k ∈ Finset.range t, (ω ^ d) ^ k = 0) →
      z ^ t = ζ →
      ∀ m < t,
        ∑ k ∈ Finset.range t, ω ^ (k * (t - m)) * combinePoly t f (ω ^ k * z) =
          (t : F) * z ^ m * f m ζ) ∧
    (∀ (t : ℕ) (f : ℕ → F → F) (ω z ζ : F),
      ω ^ t = 1 → z ^ t = ζ →
      ∀ k : ℕ, combinePoly t f (ω ^ k * z) - interpPoly t (fun j => f j ζ) (ω ^ k * z) = 0) ∧
    (∀ (t : ℕ) (f : ℕ → F → F) (τ ζ w_val : F) (P : G1) (Q : G2),
      combinePoly t f τ - interpPoly t (fun j => f j ζ) τ = w_val * (τ ^ t - ζ) →
      e (smul1 (combinePoly t f τ) P - smul1 (interpPoly t (fun j => f j ζ) τ) P) Q =
        e (smul1 w_val P) (smul2 (τ ^ t) Q - smul2 ζ Q)) := by
  have hcoset : ∀ (t : ℕ) (f : ℕ → F → F) (ω z ζ : F),
      ω ^ t = 1 → z ^ t = ζ →
      ∀ k : ℕ, combinePoly t f (ω ^ k * z) = ∑ j ∈ Finset.range t, (ω ^ k * z) ^ j * f j ζ := by
    intro t f ω z ζ hω hz k
    unfold combinePoly
    have hpow : (ω ^ k * z) ^ t = ζ := by
      rw [mul_pow, ← pow_mul, mul_comm k t, pow_mul, hω, one_pow, one_mul, hz]
    rw [hpow]
  have hidft : ∀ (t : ℕ) (f : ℕ → F → F) (ω z ζ : F),
      ω ^ t = 1 →
      (∀ d : ℕ, 0 < d → d < t → ∑ k ∈ Finset.range t, (ω ^ d) ^ k = 0) →
      z ^ t = ζ →
      ∀ m < t,
        ∑ k ∈ Finset.range t, ω ^ (k * (t - m)) * combinePoly t f (ω ^ k * z) =
          (t : F) * z ^ m * f m ζ := by
    intro t f ω z ζ hω hsum hz m hm
    have hstep1 :
        ∑ k ∈ Finset.range t, ω ^ (k * (t - m)) * combinePoly t f (ω ^ k * z) =
        ∑ k ∈ Finset.range t, ∑ j ∈ Finset.range t,
          (ω ^ (t - m + j)) ^ k * (z ^ j * f j ζ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcoset t f ω z ζ hω hz k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have hexp : k * (t - m) + k * j = (t - m + j) * k := by ring
      calc ω ^ (k * (t - m)) * (ω ^ (k * j) * z ^ j * f j ζ)
          = (ω ^ (k * (t - m)) * ω ^ (k * j)) * (z ^ j * f j ζ) := by ring
        _ = ω ^ (k * (t - m) + k * j) * (z ^ j * f j ζ) := by rw [← pow_add]
        _ = ω ^ ((t - m + j) * k) * (z ^ j * f j ζ) := by rw [hexp]
    rw [hstep1, sum_range_comm]
    have hstep2 :
        ∑ j ∈ Finset.range t, ∑ k ∈ Finset.range t, (ω ^ (t - m + j)) ^ k * (z ^ j * f j ζ) =
        ∑ j ∈ Finset.range t, if j = m then (t : F) * (z ^ j * f j ζ) else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjt : j < t := Finset.mem_range.mp hj
      rw [← Finset.sum_mul]
      by_cases hjm : j = m
      · subst hjm
        have htm : t - j + j = t := by omega
        rw [htm, hω]
        simp
      · simp only [hjm, ↓reduceIte]
        have hzero : ∑ k ∈ Finset.range t, (ω ^ (t - m + j)) ^ k = 0 := by
          by_cases hlt : j < m
          · exact hsum (t - m + j) (by omega) (by omega)
          · have hgt : m < j := by omega
            have hsplit : t - m + j = t + (j - m) := by omega
            have heq_w : ω ^ (t - m + j) = ω ^ (j - m) := by
              rw [hsplit, pow_add, hω, one_mul]
            rw [heq_w]
            exact hsum (j - m) (by omega) (by omega)
        rw [hzero, zero_mul]
    rw [hstep2, Finset.sum_ite_eq' (Finset.range t) m (fun j => (t : F) * (z ^ j * f j ζ))]
    simp only [Finset.mem_range.mpr hm, ↓reduceIte]; ring
  have hvanish : ∀ (t : ℕ) (f : ℕ → F → F) (ω z ζ : F),
      ω ^ t = 1 → z ^ t = ζ →
      ∀ k : ℕ, combinePoly t f (ω ^ k * z) - interpPoly t (fun j => f j ζ) (ω ^ k * z) = 0 := by
    intro t f ω z ζ hω hz k
    rw [hcoset t f ω z ζ hω hz k]; unfold interpPoly; exact sub_self _
  have hpair : ∀ (t : ℕ) (f : ℕ → F → F) (τ ζ w_val : F) (P : G1) (Q : G2),
      combinePoly t f τ - interpPoly t (fun j => f j ζ) τ = w_val * (τ ^ t - ζ) →
      e (smul1 (combinePoly t f τ) P - smul1 (interpPoly t (fun j => f j ζ) τ) P) Q =
        e (smul1 w_val P) (smul2 (τ ^ t) Q - smul2 ζ Q) := by
    intro t f τ ζ w_val P Q hq
    rw [← h1_sub, hq, hbilin, h2_sub]
  exact ⟨geom_sum_mul, hcoset, hidft, hvanish, hpair⟩

end B73G_1
