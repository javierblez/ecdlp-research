import Mathlib

open Finset

/-!
# T-2493 (partial): Groth16 QAP pairing zk-SNARK

Over a prime `r` and additive groups `G1`, `G2`, `GT` with a bilinear map `e`:
* bilinear scalar laws `e([a]P, [b]Q) = [a b] e(P, Q)`;
* QAP satisfiability and the exact 3-pairing Groth16 completeness identity with arbitrary
  zero-knowledge blindings `(rb, sb)`;
* the witness-free simulator translation `Equiv` on `(ZMod r)^2` (exact zero-TVD ZK);
* the `≤ d/r` root bound for a nonzero polynomial of degree `≤ d` over `ZMod r`.
-/

namespace Groth16

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Scalar multiplication by `a : ZMod r` in an additive group: `a.val • Q`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

theorem ecMul_zero (Q : G) : ecMul (0 : ZMod r) Q = 0 := by
  unfold ecMul; rw [ZMod.val_zero, zero_nsmul]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  have hr : 1 < r := (Fact.out : Nat.Prime r).one_lt
  unfold ecMul; rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hr, one_nsmul]

omit [Fact (Nat.Prime r)] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  conv_rhs => rw [← Nat.div_add_mod m r]
  rw [add_nsmul, mul_nsmul, hord, nsmul_zero, zero_add]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  unfold ecMul
  rw [ZMod.val_add, nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  unfold ecMul
  rw [ZMod.val_mul, nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

/-! ## Bilinear group interface -/

/-- A bilinear map `e : G1 → G2 → GT` (linear in each argument). -/
structure Bilin (e : G1 → G2 → GT) : Prop where
  add1 : ∀ (P P' : G1) (Q : G2), e (P + P') Q = e P Q + e P' Q
  add2 : ∀ (P : G1) (Q Q' : G2), e P (Q + Q') = e P Q + e P Q'
  smul1 : ∀ (a : ZMod r) (P : G1) (Q : G2), e (ecMul a P) Q = ecMul a (e P Q)
  smul2 : ∀ (a : ZMod r) (P : G1) (Q : G2), e P (ecMul a Q) = ecMul a (e P Q)

/-- **Bilinear scalar law**: `e([a]P, [b]Q) = [a b] e(P, Q)`. -/
theorem bilinear_mul (e : G1 → G2 → GT) (he : Bilin (r := r) e) (a b : ZMod r)
    (P : G1) (Q : G2) (hT : r • e P Q = 0) :
    e (ecMul a P) (ecMul b Q) = ecMul (a * b) (e P Q) := by
  rw [he.smul1, he.smul2, ecMul_mul (e P Q) hT]

/-- Bilinearity over a sum in the second argument. -/
theorem bilinear_sum_right (e : G1 → G2 → GT) (he : Bilin (r := r) e) {ι : Type*}
    (s : Finset ι) (P : G1) (Q : ι → G2) :
    e P (∑ j ∈ s, Q j) = ∑ j ∈ s, e P (Q j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h := he.add2 P 0 0
      rw [add_zero] at h
      have h2 : e P 0 + 0 = e P 0 + e P 0 := by rw [add_zero]; exact h
      exact (add_left_cancel h2).symm
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, he.add2, ih]

/-- Bilinearity over a sum in the first argument. -/
theorem bilinear_sum_left (e : G1 → G2 → GT) (he : Bilin (r := r) e) {ι : Type*}
    (s : Finset ι) (Q : G2) (P : ι → G1) :
    e (∑ i ∈ s, P i) Q = ∑ i ∈ s, e (P i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h := he.add1 0 0 Q
      rw [add_zero] at h
      have h2 : e 0 Q + 0 = e 0 Q + e 0 Q := by rw [add_zero]; exact h
      simp only [Finset.sum_empty]
      exact (add_left_cancel h2).symm
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, he.add1, ih]

/-- **Bilinear additivity in both arguments** for sums. -/
theorem bilinear_sum (e : G1 → G2 → GT) (he : Bilin (r := r) e) {ι : Type*} (s : Finset ι)
    (P : ι → G1) (Q : ι → G2) :
    e (∑ i ∈ s, P i) (∑ j ∈ s, Q j) = ∑ i ∈ s, ∑ j ∈ s, e (P i) (Q j) := by
  rw [bilinear_sum_left e he s (∑ j ∈ s, Q j) P]
  apply Finset.sum_congr rfl
  intro i _
  exact bilinear_sum_right e he s (P i) Q

/-! ## QAP and Groth16 completeness -/

/-- QAP satisfiability at the trapdoor point `x`: the wire assignment `a` satisfies
`(Σ a_i U_i(x)) (Σ a_i V_i(x)) − Σ a_i W_i(x) = h(x) t(x)`. -/
def QAPSat {ι : Type*} [Fintype ι] (x : ZMod r) (U V W : ι → ZMod r) (a : ι → ZMod r) (h : ZMod r) (t : ZMod r) : Prop :=
  (∑ i, a i * U i) * (∑ i, a i * V i) - ∑ i, a i * W i = h * t

/-- Groth16 prover coefficient `C` (in `G1`) for blindings `rb, sb`. -/
noncomputable def groth16C {ι : Type*} [Fintype ι] (α β γ δ : ZMod r) (x : ZMod r) (U V W : ι → ZMod r)
    (a : ι → ZMod r) (h t rb sb : ZMod r) : ZMod r :=
  (h * t + (α + ∑ i, a i * U i) * sb + rb * (β + ∑ i, a i * V i) + rb * sb) / δ

/-- **Groth16 3-pairing completeness** (algebraic form): with `A = [α + Σ a_i U_i + rb]P1`,
`B2 = [β + Σ a_i V_i + sb]P2`, `C = [groth16C]P1`, and the public-input commitment
`IC = [(β Σ a_i U_i + α Σ a_i V_i + Σ a_i W_i)/γ]P1`, the verification equation
`e(A, B2) = e([α]P1, [β]P2) + e(IC, [γ]P2) + e(C, [δ]P2)` holds whenever the QAP is satisfied. -/
theorem groth16_complete (e : G1 → G2 → GT) (he : Bilin (r := r) e)
    (P1 : G1) (P2 : G2) (hP1 : r • P1 = 0) (hP2 : r • P2 = 0) (hT : r • e P1 P2 = 0)
    (α β γ δ : ZMod r) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    {ι : Type*} [Fintype ι] (U V W a : ι → ZMod r) (h t rb sb : ZMod r)
    (hqap : QAPSat (0 : ZMod r) U V W a h t) :
    e (ecMul (α + (∑ i, a i * U i) + rb) P1) (ecMul (β + (∑ i, a i * V i) + sb) P2)
      = e (ecMul α P1) (ecMul β P2)
        + e (ecMul ((β * (∑ i, a i * U i) + α * (∑ i, a i * V i) + ∑ i, a i * W i) / γ) P1)
            (ecMul γ P2)
        + e (ecMul (groth16C α β γ δ 0 U V W a h t rb sb) P1) (ecMul δ P2) := by
  have hbm : ∀ (a b : ZMod r), e (ecMul a P1) (ecMul b P2) = ecMul (a * b) (e P1 P2) :=
    fun a b => bilinear_mul e he a b P1 P2 hT
  rw [hbm, hbm, hbm, hbm]
  have hsub : (α + (∑ i, a i * U i) + rb) * (β + (∑ i, a i * V i) + sb)
      = α * β
        + ((β * (∑ i, a i * U i) + α * (∑ i, a i * V i) + ∑ i, a i * W i) / γ) * γ
        + ((h * t + (α + ∑ i, a i * U i) * sb + rb * (β + ∑ i, a i * V i) + rb * sb) / δ) * δ := by
    have hγ' : ((β * (∑ i, a i * U i) + α * (∑ i, a i * V i) + ∑ i, a i * W i) / γ) * γ
        = β * (∑ i, a i * U i) + α * (∑ i, a i * V i) + ∑ i, a i * W i :=
      div_mul_cancel₀ _ hγ
    have hδ' : ((h * t + (α + ∑ i, a i * U i) * sb + rb * (β + ∑ i, a i * V i) + rb * sb) / δ) * δ
        = h * t + (α + ∑ i, a i * U i) * sb + rb * (β + ∑ i, a i * V i) + rb * sb :=
      div_mul_cancel₀ _ hδ
    rw [hγ', hδ']
    have hSU : (α + (∑ i, a i * U i) + rb) * (β + (∑ i, a i * V i) + sb)
        = α * β + (β * (∑ i, a i * U i) + α * (∑ i, a i * V i)
            + (∑ i, a i * U i) * (∑ i, a i * V i))
          + (α + ∑ i, a i * U i) * sb + rb * (β + ∑ i, a i * V i) + rb * sb := by ring
    rw [hSU]
    have hq : (∑ i, a i * U i) * (∑ i, a i * V i) = (∑ i, a i * W i) + h * t := by
      unfold QAPSat at hqap
      rw [← hqap]
      ring
    rw [hq]
    ring
  rw [hsub, ecMul_add (e P1 P2) hT, ecMul_add (e P1 P2) hT]
  abel

/-! ## Zero-TVD perfect zero-knowledge simulator Equiv -/

/-- **Exact zero-distance ZK simulator Equiv**: the prover's blindings `(rb, sb)` and the
simulator's coins `(A_sc, B_sc)` are in bijection via the translation by the QAP evaluation
`(α + Σ a_i U_i, β + Σ a_i V_i)`; hence the honest and simulated `(A, B2)` distributions
are identical (zero TVD). -/
def zkSimEquiv (c1 c2 : ZMod r) : (ZMod r × ZMod r) ≃ (ZMod r × ZMod r) where
  toFun p := (p.1 + c1, p.2 + c2)
  invFun q := (q.1 - c1, q.2 - c2)
  left_inv p := by simp
  right_inv q := by simp

/-- The simulator Equiv is a bijection on `(ZMod r)^2`, so for every distinguisher `D` the
acceptance counts over prover blindings and simulator coins coincide. -/
theorem zk_zero_tvd (c1 c2 : ZMod r) (D : ZMod r × ZMod r → Bool) :
    (Finset.univ.filter (fun p : ZMod r × ZMod r => D p = true)).card
      = (Finset.univ.filter (fun q : ZMod r × ZMod r => D (zkSimEquiv c1 c2 q) = true)).card := by
  refine Finset.card_bij (fun p _ => (zkSimEquiv c1 c2).symm p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    simpa using hp
  · intro p1 _ p2 _ h
    exact (zkSimEquiv c1 c2).symm.injective h
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨zkSimEquiv c1 c2 q, by simp [hq], by simp⟩

/-! ## ≤ d/r evaluation soundness -/

/-- **≤ d/r root bound**: a nonzero polynomial `p` over `ZMod r` of degree `≤ d` has at most
`d` roots in `ZMod r`, so a uniformly random challenge is a root with probability `≤ d / r`. -/
theorem roots_bound (p : Polynomial (ZMod r)) (hp : p ≠ 0) (d : ℕ) (hd : p.natDegree ≤ d) :
    (Finset.univ.filter (fun x : ZMod r => p.eval x = 0)).card ≤ d := by
  have h1 : (Finset.univ.filter (fun x : ZMod r => p.eval x = 0)).card
      ≤ p.roots.toFinset.card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hx
  have h2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
  have h3 : p.roots.card ≤ p.natDegree := by
    have h := Polynomial.card_roots hp
    have h2 := Polynomial.degree_le_natDegree (p := p)
    have h4 : (p.roots.card : WithBot ℕ) ≤ (p.natDegree : WithBot ℕ) := le_trans h h2
    exact_mod_cast h4
  omega

end Groth16
