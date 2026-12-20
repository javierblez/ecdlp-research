import Mathlib

/-!
# T-2453 (partial): BLS rogue-key attack, BDN 2-fork delinearization, BGLS aggregates,
# and RLC batch root bound

Over a prime field `ZMod r` and an abstract Type-III bilinear group `e : G1 → G2 → GT`
(additive notation, `ZMod r`-modules, bilinearity passed as explicit hypotheses):
* constructive rogue-key forgery against naive BLS multi-signatures;
* BDN weighted multi-signature completeness and 2-fork delinearization extraction;
* BGLS distinct-message aggregate completeness;
* RLC small-exponent batch root bound.
-/

open Finset

namespace BLS

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G1 G2 GT : Type} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
  [Module (ZMod r) G1] [Module (ZMod r) G2] [Module (ZMod r) GT]

/-- **Constructive rogue-key attack on naive BLS multi-signatures**: registering
`pk_adv = α • P2 - Σ pk_i` makes the aggregate key `α • P2`, so `σ = α • M` forges a valid
aggregate signature under arbitrary victim keys with no knowledge of their secrets. -/
theorem rogue_key_attack (e : G1 → G2 → GT)
    (hSL : ∀ (k : ZMod r) p q, e (k • p) q = k • e p q)
    (hSR : ∀ (k : ZMod r) p q, e p (k • q) = k • e p q)
    (P2 : G2) (M : G1) (α : ZMod r) {n : ℕ} (pk : Fin n → G2) :
    let pk_adv : G2 := α • P2 - ∑ i, pk i
    let pk_agg : G2 := (∑ i, pk i) + pk_adv
    e (α • M) P2 = e M pk_agg := by
  intro pk_adv pk_agg
  have hagg : pk_agg = α • P2 := by
    simp only [pk_agg, pk_adv]
    abel
  rw [hagg, hSR, hSL]

/-- **BDN weighted multi-signature completeness**: with aggregate key
`pk_agg = Σ t_i • pk_i` (`pk_i = x_i • P2`) and aggregate signature
`σ = Σ (t_i * x_i) • M`, verification `e σ P2 = e M pk_agg` holds. -/
theorem bdn_complete (e : G1 → G2 → GT)
    (hSL : ∀ (k : ZMod r) p q, e (k • p) q = k • e p q)
    (hSR : ∀ (k : ZMod r) p q, e p (k • q) = k • e p q)
    (hL : ∀ a b q, e (a + b) q = e a q + e b q)
    (hR : ∀ p a b, e p (a + b) = e p a + e p b)
    (P2 : G2) (M : G1) {n : ℕ} (t x : Fin n → ZMod r) :
    e (∑ i, (t i * x i) • M) P2 = e M (∑ i, (t i * x i) • P2) := by
  rw [← Finset.sum_smul, ← Finset.sum_smul, hSL, hSR]

/-- **BDN 2-fork delinearization**: two transcripts with distinct victim weights `t1 ≠ t2`
and the same unknown rogue aggregate `R` satisfy `σ1 = (t1 * x + R) • M`,
`σ2 = (t2 * x + R) • M`; then `x • M = (t1 - t2)⁻¹ • (σ1 - σ2)`, which yields the co-CDH
solution `e (x • M) P2 = e M (x • P2)`. -/
theorem bdn_two_fork_extract (e : G1 → G2 → GT)
    (hSL : ∀ (k : ZMod r) p q, e (k • p) q = k • e p q)
    (hSR : ∀ (k : ZMod r) p q, e p (k • q) = k • e p q)
    (P2 : G2) (M : G1) (x R t1 t2 : ZMod r) (σ1 σ2 : G1)
    (h1 : σ1 = (t1 * x + R) • M) (h2 : σ2 = (t2 * x + R) • M) (hne : t1 ≠ t2) :
    x • M = (t1 - t2)⁻¹ • (σ1 - σ2) ∧
      e (x • M) P2 = e M (x • P2) := by
  have hden : t1 - t2 ≠ 0 := sub_ne_zero.mpr hne
  constructor
  · rw [h1, h2, ← sub_smul]
    have hcoef : (t1 * x + R) - (t2 * x + R) = (t1 - t2) * x := by ring
    rw [hcoef, smul_smul]
    congr 1
    rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul]
  · rw [hSL, hSR]

/-- Sum-additivity of a bilinear map in the left argument. -/
lemma bil_sum_left (e : G1 → G2 → GT) (hL : ∀ a b q, e (a + b) q = e a q + e b q)
    {ι : Type*} (S : Finset ι) (f : ι → G1) (q : G2) :
    e (∑ i ∈ S, f i) q = ∑ i ∈ S, e (f i) q := by
  classical
  have h0 : e 0 q = 0 := by
    have h := hL 0 0 q
    rw [zero_add] at h
    have := congrArg (fun y : GT => y - e 0 q) h
    simpa using this.symm
  induction S using Finset.induction_on with
  | empty => simp [h0]
  | insert a S ha ih =>
      rw [Finset.sum_insert ha, hL, ih, Finset.sum_insert ha]

/-- **BGLS distinct-message aggregate completeness**: with `σ = Σ x_i • M_i` and
`pk_i = x_i • P2`, verification `e σ P2 = Σ e M_i pk_i` holds. -/
theorem bgls_complete (e : G1 → G2 → GT)
    (hSL : ∀ (k : ZMod r) p q, e (k • p) q = k • e p q)
    (hSR : ∀ (k : ZMod r) p q, e p (k • q) = k • e p q)
    (hL : ∀ a b q, e (a + b) q = e a q + e b q)
    (P2 : G2) {n : ℕ} (x : Fin n → ZMod r) (M : Fin n → G1) :
    e (∑ i, x i • M i) P2 = ∑ i, x i • e (M i) P2 := by
  rw [bil_sum_left e hL]
  apply Finset.sum_congr rfl
  intro i _
  rw [hSL]

/-- **RLC small-exponent batch root bound**: a nonzero polynomial `f` of degree `≤ n - 1`
over `ZMod r` vanishes on at most `n - 1` points of any finite weight set `S ⊆ ZMod r`. -/
theorem rlc_root_bound (f : Polynomial (ZMod r)) (hf : f ≠ 0) (n : ℕ) (hd : f.natDegree ≤ n - 1)
    (S : Finset (ZMod r)) :
    (S.filter (fun s => f.eval s = 0)).card ≤ n - 1 := by
  classical
  have h1 : (S.filter (fun s => f.eval s = 0)) ⊆ f.roots.toFinset := by
    intro s hs
    simp only [Finset.mem_filter] at hs
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
    exact hs.2
  calc (S.filter (fun s => f.eval s = 0)).card ≤ f.roots.toFinset.card :=
        Finset.card_le_card h1
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ ≤ n - 1 := hd

end BLS
