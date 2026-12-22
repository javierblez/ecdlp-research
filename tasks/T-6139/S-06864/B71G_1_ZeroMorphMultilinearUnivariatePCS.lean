import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Ring

namespace B71G_1

open Finset

def univEmbed {F : Type*} [CommRing F] (n : ℕ) (f : ℕ → F) (x : F) : F :=
  ∑ i ∈ Finset.range (2 ^ n), f i * x ^ i

def phiPoly {F : Type*} [CommRing F] (m : ℕ) (x : F) : F :=
  ∑ j ∈ Finset.range (2 ^ m), x ^ j

def mleEval {F : Type*} [CommRing F] : ℕ → (ℕ → F) → (ℕ → F) → F
  | 0, f, _ => f 0
  | n + 1, f, z =>
      (1 - z n) * mleEval n f z + z n * mleEval n (fun i => f (i + 2 ^ n)) z

def zmQuot {F : Type*} [CommRing F] : ℕ → (ℕ → F) → (ℕ → F) → ℕ → ℕ → F
  | 0, _, _, _ => fun _ => 0
  | n + 1, f, z, k =>
      if k = n then
        fun i => f (i + 2 ^ n) - f i
      else
        zmQuot n (fun i => (1 - z n) * f i + z n * f (i + 2 ^ n)) z k

private theorem mleEval_linear {F : Type*} [CommRing F] (n : ℕ)
    (a b : F) (f g z : ℕ → F) :
    mleEval n (fun i => a * f i + b * g i) z = a * mleEval n f z + b * mleEval n g z := by
  induction n generalizing f g with
  | zero => simp [mleEval]
  | succ n ih =>
    simp only [mleEval]
    rw [ih f g, ih (fun i => f (i + 2 ^ n)) (fun i => g (i + 2 ^ n))]
    ring

private theorem phi_succ {F : Type*} [CommRing F] (m : ℕ) (x : F) :
    phiPoly (m + 1) x = (1 + x ^ (2 ^ m)) * phiPoly m x := by
  unfold phiPoly
  have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  rw [h2, Finset.sum_range_add]
  have hshift : ∑ j ∈ Finset.range (2 ^ m), x ^ (2 ^ m + j) =
      x ^ (2 ^ m) * ∑ j ∈ Finset.range (2 ^ m), x ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
  rw [hshift]; ring

private theorem phi_geom {F : Type*} [CommRing F] (m : ℕ) (x : F) :
    (x - 1) * phiPoly m x = x ^ (2 ^ m) - 1 := by
  induction m with
  | zero =>
    unfold phiPoly; simp
  | succ m ih =>
    rw [phi_succ]
    have hpow : x ^ (2 ^ (m + 1)) = (x ^ (2 ^ m)) ^ 2 := by
      rw [pow_succ, pow_mul]
    calc (x - 1) * ((1 + x ^ (2 ^ m)) * phiPoly m x)
        = (1 + x ^ (2 ^ m)) * ((x - 1) * phiPoly m x) := by ring
      _ = (1 + x ^ (2 ^ m)) * (x ^ (2 ^ m) - 1) := by rw [ih]
      _ = (x ^ (2 ^ m)) ^ 2 - 1 := by ring
      _ = x ^ (2 ^ (m + 1)) - 1 := by rw [hpow]

private theorem phi_add {F : Type*} [CommRing F] (k d : ℕ) (x : F) :
    phiPoly (k + d) x = phiPoly k x * phiPoly d (x ^ (2 ^ k)) := by
  induction d with
  | zero =>
    unfold phiPoly; simp
  | succ d ih =>
    have hkd : k + (d + 1) = (k + d) + 1 := by omega
    rw [hkd, phi_succ, ih, phi_succ]
    have hp : (x ^ (2 ^ k)) ^ (2 ^ d) = x ^ (2 ^ (k + d)) := by
      rw [← pow_mul, ← pow_add]
    rw [hp]; ring

private theorem univ_succ {F : Type*} [CommRing F] (n : ℕ) (f : ℕ → F) (x : F) :
    univEmbed (n + 1) f x =
      univEmbed n f x + x ^ (2 ^ n) * univEmbed n (fun i => f (i + 2 ^ n)) x := by
  unfold univEmbed
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  rw [h2, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm (2 ^ n) i, pow_add]; ring

private theorem univ_linear {F : Type*} [CommRing F] (n : ℕ)
    (a b : F) (f g : ℕ → F) (x : F) :
    univEmbed n (fun i => a * f i + b * g i) x = a * univEmbed n f x + b * univEmbed n g x := by
  unfold univEmbed
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem univ_sub {F : Type*} [CommRing F] (n : ℕ) (f g : ℕ → F) (x : F) :
    univEmbed n (fun i => f i - g i) x = univEmbed n f x - univEmbed n g x := by
  have h := univ_linear n 1 (-1) f g x
  simpa [sub_eq_add_neg] using h

/-- `ZeroMorph` (Koh-Taqi et al., 2023) Multilinear-to-Univariate Isomorphism, Arbitrary-`n`
    Constructive Quotient Folding Identity & Batched Single-Pairing KZG Verification Theorem. -/
theorem zeromorph_multilinear_univariate_pcs
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2)
    (h1_add : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (h1_zero : ∀ P : G1, smul1 0 P = 0)
    (h1_sub : ∀ (a b : F) (P : G1), smul1 (a - b) P = smul1 a P - smul1 b P)
    (h2_sub : ∀ (a b : F) (Q : G2), smul2 (a - b) Q = smul2 a Q - smul2 b Q)
    (e : G1 → G2 → GT)
    (hbilin : ∀ (a b : F) (P : G1) (Q : G2), e (smul1 (a * b) P) Q = e (smul1 a P) (smul2 b Q)) :
    (∀ (m : ℕ) (x : F), (x - 1) * phiPoly m x = x ^ (2 ^ m) - 1 ∧
      phiPoly (m + 1) x = (1 + x ^ (2 ^ m)) * phiPoly m x) ∧
    (∀ (k d : ℕ) (x : F), phiPoly (k + d) x = phiPoly k x * phiPoly d (x ^ (2 ^ k))) ∧
    (∀ (n : ℕ) (f z : ℕ → F) (x : F),
      univEmbed n f x - mleEval n f z * phiPoly n x =
        ∑ k ∈ Finset.range n,
          (x ^ (2 ^ k) * phiPoly (n - 1 - k) (x ^ (2 ^ (k + 1))) -
           z k * phiPoly (n - k) (x ^ (2 ^ k))) * univEmbed k (zmQuot n f z k) x) ∧
    (∀ (n : ℕ) (f z : ℕ → F) (τ x y α : F) (P : G1) (Q : G2) (w_val : F),
      let v := mleEval n f z
      let coeff (k : ℕ) : F :=
        x ^ (2 ^ k) * phiPoly (n - 1 - k) (x ^ (2 ^ (k + 1))) - z k * phiPoly (n - k) (x ^ (2 ^ k))
      let Z_poly : F :=
        univEmbed n f τ - v * phiPoly n x -
          ∑ k ∈ Finset.range n, coeff k * univEmbed k (zmQuot n f z k) τ
      let deg_poly : F :=
        ∑ k ∈ Finset.range n,
          y ^ k * (τ ^ (2 ^ n - 2 ^ k) - x ^ (2 ^ n - 2 ^ k)) * univEmbed k (zmQuot n f z k) τ
      Z_poly + α * deg_poly = w_val * (τ - x) →
      e (smul1 (Z_poly + α * deg_poly) P) Q = e (smul1 w_val P) (smul2 τ Q - smul2 x Q)) := by
  have hzm : ∀ (n : ℕ) (f z : ℕ → F) (x : F),
      univEmbed n f x - mleEval n f z * phiPoly n x =
        ∑ k ∈ Finset.range n,
          (x ^ (2 ^ k) * phiPoly (n - 1 - k) (x ^ (2 ^ (k + 1))) -
           z k * phiPoly (n - k) (x ^ (2 ^ k))) * univEmbed k (zmQuot n f z k) x := by
    intro n
    induction n with
    | zero =>
      intro f z x
      unfold univEmbed phiPoly mleEval; simp
    | succ n ih =>
      intro f z x
      set f1 : ℕ → F := fun i => f (i + 2 ^ n)
      set f_fold : ℕ → F := fun i => (1 - z n) * f i + z n * f1 i
      have hfold_univ :
          univEmbed (n + 1) f x =
            (1 + x ^ (2 ^ n)) * univEmbed n f_fold x +
            (x ^ (2 ^ n) - z n * (1 + x ^ (2 ^ n))) * univEmbed n (fun i => f1 i - f i) x := by
        rw [univ_succ, univ_linear, univ_sub]; ring
      have hfold_mle : mleEval (n + 1) f z = mleEval n f_fold z := by
        simp only [mleEval, f_fold, f1]
        rw [mleEval_linear]
      rw [hfold_univ, hfold_mle, phi_succ]
      have hlhs :
          (1 + x ^ (2 ^ n)) * univEmbed n f_fold x +
            (x ^ (2 ^ n) - z n * (1 + x ^ (2 ^ n))) * univEmbed n (fun i => f1 i - f i) x -
            mleEval n f_fold z * ((1 + x ^ (2 ^ n)) * phiPoly n x) =
          (1 + x ^ (2 ^ n)) * (univEmbed n f_fold x - mleEval n f_fold z * phiPoly n x) +
            (x ^ (2 ^ n) - z n * (1 + x ^ (2 ^ n))) * univEmbed n (fun i => f1 i - f i) x := by ring
      rw [hlhs, ih f_fold z x, Finset.mul_sum, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have hne : k ≠ n := Nat.ne_of_lt hkn
        have hq : zmQuot (n + 1) f z k = zmQuot n f_fold z k := by
          simp [zmQuot, hne, f_fold, f1]
        rw [hq]
        have h1 : (1 + x ^ (2 ^ n)) * phiPoly (n - 1 - k) (x ^ (2 ^ (k + 1))) =
            phiPoly (n - k) (x ^ (2 ^ (k + 1))) := by
          have hsub : n - k = (n - 1 - k) + 1 := by omega
          rw [hsub, phi_succ]
          have hp : (x ^ (2 ^ (k + 1))) ^ (2 ^ (n - 1 - k)) = x ^ (2 ^ n) := by
            rw [← pow_mul, ← pow_add]; congr 2; omega
          rw [hp]
        have h2 : (1 + x ^ (2 ^ n)) * phiPoly (n - k) (x ^ (2 ^ k)) =
            phiPoly (n + 1 - k) (x ^ (2 ^ k)) := by
          have hsub : n + 1 - k = (n - k) + 1 := by omega
          rw [hsub, phi_succ]
          have hp : (x ^ (2 ^ k)) ^ (2 ^ (n - k)) = x ^ (2 ^ n) := by
            rw [← pow_mul, ← pow_add]; congr 2; omega
          rw [hp]
        calc (1 + x ^ (2 ^ n)) *
              ((x ^ (2 ^ k) * phiPoly (n - 1 - k) (x ^ (2 ^ (k + 1))) -
                z k * phiPoly (n - k) (x ^ (2 ^ k))) * univEmbed k (zmQuot n f_fold z k) x)
            = (x ^ (2 ^ k) * ((1 + x ^ (2 ^ n)) * phiPoly (n - 1 - k) (x ^ (2 ^ (k + 1)))) -
               z k * ((1 + x ^ (2 ^ n)) * phiPoly (n - k) (x ^ (2 ^ k)))) *
              univEmbed k (zmQuot n f_fold z k) x := by ring
          _ = (x ^ (2 ^ k) * phiPoly (n - k) (x ^ (2 ^ (k + 1))) -
               z k * phiPoly (n + 1 - k) (x ^ (2 ^ k))) *
              univEmbed k (zmQuot n f_fold z k) x := by rw [h1, h2]
      · have hqn : zmQuot (n + 1) f z n = fun i => f1 i - f i := by simp [zmQuot, f1]
        have hp0 : phiPoly (n + 1 - 1 - n) (x ^ (2 ^ (n + 1))) = 1 := by
          have h0 : n + 1 - 1 - n = 0 := by omega
          rw [h0]; unfold phiPoly; simp
        have hp1 : phiPoly (n + 1 - n) (x ^ (2 ^ n)) = 1 + x ^ (2 ^ n) := by
          have hs : n + 1 - n = 1 := by omega
          rw [hs, phi_succ]; unfold phiPoly; simp
        rw [hqn, hp0, hp1]; ring
  have hpair : ∀ (n : ℕ) (f z : ℕ → F) (τ x y α : F) (P : G1) (Q : G2) (w_val : F),
      let v := mleEval n f z
      let coeff (k : ℕ) : F :=
        x ^ (2 ^ k) * phiPoly (n - 1 - k) (x ^ (2 ^ (k + 1))) - z k * phiPoly (n - k) (x ^ (2 ^ k))
      let Z_poly : F :=
        univEmbed n f τ - v * phiPoly n x -
          ∑ k ∈ Finset.range n, coeff k * univEmbed k (zmQuot n f z k) τ
      let deg_poly : F :=
        ∑ k ∈ Finset.range n,
          y ^ k * (τ ^ (2 ^ n - 2 ^ k) - x ^ (2 ^ n - 2 ^ k)) * univEmbed k (zmQuot n f z k) τ
      Z_poly + α * deg_poly = w_val * (τ - x) →
      e (smul1 (Z_poly + α * deg_poly) P) Q = e (smul1 w_val P) (smul2 τ Q - smul2 x Q) := by
    intro n f z τ x y α P Q w_val v coeff Z_poly deg_poly hquot
    rw [hquot, hbilin w_val (τ - x) P Q, h2_sub]
  exact ⟨fun m x => ⟨phi_geom m x, phi_succ m x⟩, phi_add, hzm, hpair⟩

end B71G_1
