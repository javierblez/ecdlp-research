import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B77G_1

open Finset

def hyperEval {F : Type*} [CommRing F] (N : ℕ) (f : ℕ → F) (x : F) : F :=
  ∑ i ∈ Finset.range N, f i * x ^ i

def foldStep {F : Type*} [CommRing F] (r : F) (f : ℕ → F) (j : ℕ) : F :=
  (1 - r) * f (2 * j) + r * f (2 * j + 1)

def hyperFold {F : Type*} [CommRing F] : ℕ → (ℕ → F) → (ℕ → F) → F
  | 0, _, f => f 0
  | n + 1, r, f => hyperFold n (fun k => r (k + 1)) (foldStep (r 0) f)

def mleEval {F : Type*} [CommRing F] (n : ℕ) (f r : ℕ → F) : F :=
  ∑ i ∈ Finset.range (2 ^ n),
    f i * ∏ b ∈ Finset.range n, if (i / 2 ^ b) % 2 = 0 then (1 - r b) else r b

private theorem sum_range_even_odd {F : Type*} [CommRing F] (m : ℕ) (g : ℕ → F) :
    (∑ i ∈ Finset.range (2 * m), g i) =
      ∑ j ∈ Finset.range m, (g (2 * j) + g (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private theorem hyperFold_eq_mle {F : Type*} [CommRing F] (n : ℕ) :
    ∀ (r f : ℕ → F), hyperFold n r f = mleEval n f r := by
  induction n with
  | zero =>
    intro r f; unfold hyperFold mleEval; simp
  | succ n ih =>
    intro r f
    change hyperFold n (fun k => r (k + 1)) (foldStep (r 0) f) = mleEval (n + 1) f r
    rw [ih (fun k => r (k + 1)) (foldStep (r 0) f)]
    unfold mleEval foldStep
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [hpow, sum_range_even_odd]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hev : (∏ b ∈ Finset.range (n + 1), if (2 * j / 2 ^ b) % 2 = 0 then (1 - r b) else r b) =
        (∏ b ∈ Finset.range n, if (j / 2 ^ b) % 2 = 0 then (1 - r (b + 1)) else r (b + 1)) * (1 - r 0) := by
      rw [Finset.prod_range_succ']
      have h0 : (2 * j / 2 ^ 0) % 2 = 0 := by omega
      rw [h0]; simp only [ite_true]
      congr 1
      refine Finset.prod_congr rfl fun b _ => ?_
      have hdiv : 2 * j / 2 ^ (b + 1) = j / 2 ^ b := by
        rw [pow_succ', Nat.mul_div_mul_left _ _ (by omega)]
      rw [hdiv]
    have hodd : (∏ b ∈ Finset.range (n + 1), if ((2 * j + 1) / 2 ^ b) % 2 = 0 then (1 - r b) else r b) =
        (∏ b ∈ Finset.range n, if (j / 2 ^ b) % 2 = 0 then (1 - r (b + 1)) else r (b + 1)) * r 0 := by
      rw [Finset.prod_range_succ']
      have h0 : (2 * j + 1) / 2 ^ 0 % 2 ≠ 0 := by omega
      rw [if_neg h0]
      congr 1
      refine Finset.prod_congr rfl fun b _ => ?_
      have hdiv : (2 * j + 1) / 2 ^ (b + 1) = j / 2 ^ b := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have h2j : (2 * j + 1) / 2 = j := by omega
        rw [h2j]
      rw [hdiv]
    rw [hev, hodd]; ring

/-- `HyperKZG` (Setty-Lee, 2023) Division-Free Even/Odd Univariate Folding, `n`-Round Multilinear
    Collapse & Batched Three-Point `{β, -β, β^2}` Single-Pairing Bilinear Check Theorem. -/
theorem hyperkzg_multilinear_pcs
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (powGT : F → GT → GT)
    (e : G1 → G2 → GT)
    (h1_addL : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_addR : ∀ (a : F) (P Q : G1), smul1 a (P + Q) = smul1 a P + smul1 a Q)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q * e P2 Q)
    (he_addR : ∀ (P : G1) (Q1 Q2 : G2), e P (Q1 + Q2) = e P Q1 * e P Q2)
    (he_negL : ∀ (P : G1) (Q : G2), e (-P) Q = (e P Q)⁻¹)
    (he_negR : ∀ (P : G1) (Q : G2), e P (-Q) = (e P Q)⁻¹)
    (hpow_mul : ∀ (c : F) (g1 g2 : GT), powGT c (g1 * g2) = powGT c g1 * powGT c g2)
    (hpow_eL : ∀ (c : F) (P : G1) (Q : G2), e (smul1 c P) Q = powGT c (e P Q))
    (hpow_eR : ∀ (c : F) (P : G1) (Q : G2), e P (smul2 c Q) = powGT c (e P Q)) :
    (∀ (m : ℕ) (f : ℕ → F) (r x : F),
      2 * x * hyperEval m (foldStep r f) (x ^ 2) =
        (1 - r) * x * (hyperEval (2 * m) f x + hyperEval (2 * m) f (-x)) +
        r * (hyperEval (2 * m) f x - hyperEval (2 * m) f (-x))) ∧
    (∀ (n : ℕ) (r f : ℕ → F), hyperFold n r f = mleEval n f r) ∧
    (∀ (G1g : G1) (G2g H2 : G2) (Cp Cn Cs Wp Wn Ws : G1) (yp yn ys β δ : F),
      e (Cp - smul1 yp G1g) G2g = e Wp (H2 - smul2 β G2g) →
      e (Cn - smul1 yn G1g) G2g = e Wn (H2 - smul2 (-β) G2g) →
      e (Cs - smul1 ys G1g) G2g = e Ws (H2 - smul2 (β ^ 2) G2g) →
      e ((Cp + smul1 δ Cn + smul1 (δ ^ 2) Cs) - smul1 (yp + δ * yn + δ ^ 2 * ys) G1g +
          smul1 β Wp + smul1 (δ * (-β)) Wn + smul1 (δ ^ 2 * β ^ 2) Ws) G2g =
        e (Wp + smul1 δ Wn + smul1 (δ ^ 2) Ws) H2) := by
  have hstep : ∀ (m : ℕ) (f : ℕ → F) (r x : F),
      2 * x * hyperEval m (foldStep r f) (x ^ 2) =
        (1 - r) * x * (hyperEval (2 * m) f x + hyperEval (2 * m) f (-x)) +
        r * (hyperEval (2 * m) f x - hyperEval (2 * m) f (-x)) := by
    intro m f r x
    unfold hyperEval foldStep
    rw [sum_range_even_odd m (fun i => f i * x ^ i), sum_range_even_odd m (fun i => f i * (-x) ^ i)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : (-x) ^ (2 * j) = (x ^ 2) ^ j := by
      rw [pow_mul]; have hsq : (-x) ^ 2 = x ^ 2 := by ring
      rw [hsq]
    have hno : (-x) ^ (2 * j + 1) = -((x ^ 2) ^ j * x) := by
      rw [pow_succ, hne]; ring
    have hpe : x ^ (2 * j) = (x ^ 2) ^ j := by rw [pow_mul]
    have hpo : x ^ (2 * j + 1) = (x ^ 2) ^ j * x := by rw [pow_succ, hpe]
    rw [hne, hno, hpe, hpo]; ring
  have hpair : ∀ (G1g : G1) (G2g H2 : G2) (Cp Cn Cs Wp Wn Ws : G1) (yp yn ys β δ : F),
      e (Cp - smul1 yp G1g) G2g = e Wp (H2 - smul2 β G2g) →
      e (Cn - smul1 yn G1g) G2g = e Wn (H2 - smul2 (-β) G2g) →
      e (Cs - smul1 ys G1g) G2g = e Ws (H2 - smul2 (β ^ 2) G2g) →
      e ((Cp + smul1 δ Cn + smul1 (δ ^ 2) Cs) - smul1 (yp + δ * yn + δ ^ 2 * ys) G1g +
          smul1 β Wp + smul1 (δ * (-β)) Wn + smul1 (δ ^ 2 * β ^ 2) Ws) G2g =
        e (Wp + smul1 δ Wn + smul1 (δ ^ 2) Ws) H2 := by
    intro G1g G2g H2 Cp Cn Cs Wp Wn Ws yp yn ys β δ hp hn hs
    have hrearr : ∀ (C W : G1) (y z : F),
        e (C - smul1 y G1g) G2g = e W (H2 - smul2 z G2g) →
        e (C - smul1 y G1g + smul1 z W) G2g = e W H2 := by
      intro C W y z h
      rw [sub_eq_add_neg H2, he_addR, he_negR, hpow_eR] at h
      rw [he_addL, h, hpow_eL, inv_mul_cancel_right]
    have h1 := hrearr Cp Wp yp β hp
    have h2 := hrearr Cn Wn yn (-β) hn
    have h3 := hrearr Cs Ws ys (β ^ 2) hs
    have hsum_eq :
        (Cp + smul1 δ Cn + smul1 (δ ^ 2) Cs) - smul1 (yp + δ * yn + δ ^ 2 * ys) G1g +
          smul1 β Wp + smul1 (δ * (-β)) Wn + smul1 (δ ^ 2 * β ^ 2) Ws =
        (Cp - smul1 yp G1g + smul1 β Wp) +
        (smul1 δ Cn - smul1 (δ * yn) G1g + smul1 (δ * (-β)) Wn) +
        (smul1 (δ ^ 2) Cs - smul1 (δ ^ 2 * ys) G1g + smul1 (δ ^ 2 * β ^ 2) Ws) := by
      rw [h1_addL, h1_addL]; abel
    have hscale : ∀ (c : F) (C W : G1) (y z : F),
        e (smul1 c C - smul1 (c * y) G1g + smul1 (c * z) W) G2g =
          powGT c (e (C - smul1 y G1g + smul1 z W) G2g) := by
      intro c C W y z
      have hneg1 : ∀ (a : F) (P : G1), e (-(smul1 a P)) G2g = (powGT a (e P G2g))⁻¹ := fun a P => by
        rw [he_negL, hpow_eL]
      have hpow_inv : ∀ (a : F) (g : GT), powGT a g⁻¹ = (powGT a g)⁻¹ := fun a g => by
        have h1g : powGT a 1 = 1 := by
          have := hpow_mul a 1 1; rw [mul_one] at this
          exact mul_left_cancel (a := powGT a 1) (by rw [mul_one]; exact this.symm)
        have hmul_inv : powGT a g * powGT a g⁻¹ = 1 := by rw [← hpow_mul, mul_inv_cancel, h1g]
        exact eq_inv_of_mul_eq_one_right hmul_inv
      rw [h1_mul c y, h1_mul c z, sub_eq_add_neg, sub_eq_add_neg, he_addL, he_addL, he_addL, he_addL,
          he_negL, he_negL, hpow_mul, hpow_mul, hpow_inv, hpow_eL, hpow_eL, hpow_eL, hpow_eL]
    rw [hsum_eq, he_addL, he_addL, hscale δ Cn Wn yn (-β), hscale (δ ^ 2) Cs Ws ys (β ^ 2),
        h1, h2, h3, he_addL, he_addL, hpow_eL, hpow_eL]
  exact ⟨hstep, hyperFold_eq_mle, hpair⟩

end B77G_1
