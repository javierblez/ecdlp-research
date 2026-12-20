import Mathlib

/-!
# T-2448 (partial): Bulletproofs Inner-Product Argument — folding core

Over a prime field `ZMod r` and an additive `ZMod r`-module `G`:
* inner product `ip a b = Σ a_i b_i`, Pedersen-style IPA commitment;
* single-round folding `a' = x aL + x⁻¹ aR`, `b' = x⁻¹ bL + x bR`,
  `g' = x⁻¹ gL + x gR`, `h' = x hL + x⁻¹ hR`;
* exact inner-product folding identity and commitment invariant
  `ipaCommit g' h' u a' b' = ipaCommit g h u a b + x^2 • L + (x⁻¹)^2 • R`.
-/

open Finset

namespace IPA

variable {r : ℕ} [Fact (Nat.Prime r)]

/-- Inner product of two vectors over `ZMod r`. -/
def ip {n : ℕ} (a b : Fin n → ZMod r) : ZMod r := ∑ i, a i * b i

/-- Pedersen-style IPA commitment in an additive `ZMod r`-module `G`. -/
noncomputable def ipaCommit {G : Type*} [AddCommGroup G] [Module (ZMod r) G] {n : ℕ}
    (g h : Fin n → G) (u : G) (a b : Fin n → ZMod r) : G :=
  (∑ i, a i • g i) + (∑ i, b i • h i) + ip a b • u

/-- Left half of a vector of length `2m`. -/
def halfL {α : Type*} {m : ℕ} (a : Fin (m + m) → α) : Fin m → α :=
  fun i => a (finSumFinEquiv (Sum.inl i))

/-- Right half of a vector of length `2m`. -/
def halfR {α : Type*} {m : ℕ} (a : Fin (m + m) → α) : Fin m → α :=
  fun i => a (finSumFinEquiv (Sum.inr i))

lemma sum_half {α : Type*} {m : ℕ} [AddCommMonoid α] (f : Fin (m + m) → α) :
    ∑ i : Fin (m + m), f i = (∑ i : Fin m, f (finSumFinEquiv (Sum.inl i))) +
      (∑ i : Fin m, f (finSumFinEquiv (Sum.inr i))) := by
  rw [← Equiv.sum_comp finSumFinEquiv f, Fintype.sum_sum_type]

/-- Folded `a' = x * aL + x⁻¹ * aR`. -/
def foldA {m : ℕ} (x : ZMod r) (a : Fin (m + m) → ZMod r) : Fin m → ZMod r :=
  fun i => x * halfL a i + x⁻¹ * halfR a i

/-- Folded `b' = x⁻¹ * bL + x * bR`. -/
def foldB {m : ℕ} (x : ZMod r) (b : Fin (m + m) → ZMod r) : Fin m → ZMod r :=
  fun i => x⁻¹ * halfL b i + x * halfR b i

/-- Folded generators `g' = x⁻¹ • gL + x • gR`. -/
noncomputable def foldG {G : Type*} [AddCommGroup G] [Module (ZMod r) G] {m : ℕ}
    (x : ZMod r) (g : Fin (m + m) → G) : Fin m → G :=
  fun i => x⁻¹ • halfL g i + x • halfR g i

/-- Folded generators `h' = x • hL + x⁻¹ • hR`. -/
noncomputable def foldH {G : Type*} [AddCommGroup G] [Module (ZMod r) G] {m : ℕ}
    (x : ZMod r) (h : Fin (m + m) → G) : Fin m → G :=
  fun i => x • halfL h i + x⁻¹ • halfR h i

/-- **Single-round IPA inner-product folding identity**:
`ip a' b' = ip a b + x^2 * ip aL bR + (x^-1)^2 * ip aR bL`. -/
theorem ip_fold {m : ℕ} (x : ZMod r) (hx : x ≠ 0) (a b : Fin (m + m) → ZMod r) :
    ip (foldA x a) (foldB x b) =
      ip a b + x ^ 2 * ip (halfL a) (halfR b) + (x⁻¹) ^ 2 * ip (halfR a) (halfL b) := by
  unfold ip
  rw [sum_half (fun i => a i * b i)]
  simp only [foldA, foldB, halfL, halfR]
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  ring

/-- Cross-term `L` of the single-round IPA:
`L = Σ aL_i • gR_i + Σ bR_i • hL_i + ip aL bR • u`. -/
noncomputable def ipaL {G : Type*} [AddCommGroup G] [Module (ZMod r) G] {m : ℕ}
    (g h : Fin (m + m) → G) (u : G) (a b : Fin (m + m) → ZMod r) : G :=
  (∑ i, halfL a i • halfR g i) + (∑ i, halfR b i • halfL h i) + ip (halfL a) (halfR b) • u

/-- Cross-term `R` of the single-round IPA:
`R = Σ aR_i • gL_i + Σ bL_i • hR_i + ip aR bL • u`. -/
noncomputable def ipaR {G : Type*} [AddCommGroup G] [Module (ZMod r) G] {m : ℕ}
    (g h : Fin (m + m) → G) (u : G) (a b : Fin (m + m) → ZMod r) : G :=
  (∑ i, halfR a i • halfL g i) + (∑ i, halfL b i • halfR h i) + ip (halfR a) (halfL b) • u


/-- Scalar folding identity for the `a`-side: `(x a1 + x⁻¹ a2) • (x⁻¹ • g1 + x • g2)
= a1 • g1 + x^2 • (a1 • g2) + (x⁻¹)^2 • (a2 • g1) + a2 • g2`. -/
lemma fold_smul_a {G : Type*} [AddCommGroup G] [Module (ZMod r) G] (x : ZMod r) (hx : x ≠ 0)
    (a1 a2 : ZMod r) (g1 g2 : G) :
    (x * a1 + x⁻¹ * a2) • (x⁻¹ • g1 + x • g2) =
      a1 • g1 + x ^ 2 • (a1 • g2) + (x⁻¹) ^ 2 • (a2 • g1) + a2 • g2 := by
  rw [smul_add, add_smul, add_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  have h1 : x * a1 * x⁻¹ = a1 := by field_simp
  have h2 : x * a1 * x = x ^ 2 * a1 := by ring
  have h3 : x⁻¹ * a2 * x⁻¹ = (x⁻¹) ^ 2 * a2 := by ring
  have h4 : x⁻¹ * a2 * x = a2 := by field_simp
  rw [h1, h2, h3, h4]
  simp only [smul_smul]
  abel

/-- Scalar folding identity for the `b`-side: `(x⁻¹ b1 + x b2) • (x • h1 + x⁻¹ • h2)
= b1 • h1 + (x⁻¹)^2 • (b1 • h2) + x^2 • (b2 • h1) + b2 • h2`. -/
lemma fold_smul_b {G : Type*} [AddCommGroup G] [Module (ZMod r) G] (x : ZMod r) (hx : x ≠ 0)
    (b1 b2 : ZMod r) (h1 h2 : G) :
    (x⁻¹ * b1 + x * b2) • (x • h1 + x⁻¹ • h2) =
      b1 • h1 + (x⁻¹) ^ 2 • (b1 • h2) + x ^ 2 • (b2 • h1) + b2 • h2 := by
  rw [smul_add, add_smul, add_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  have h1 : x⁻¹ * b1 * x = b1 := by field_simp
  have h2 : x⁻¹ * b1 * x⁻¹ = (x⁻¹) ^ 2 * b1 := by ring
  have h3 : x * b2 * x = x ^ 2 * b2 := by ring
  have h4 : x * b2 * x⁻¹ = b2 := by field_simp
  rw [h1, h2, h3, h4]
  simp only [smul_smul]
  abel

/-- **Single-round IPA commitment invariant**:
`ipaCommit g' h' u a' b' = ipaCommit g h u a b + x^2 • L + (x⁻¹)^2 • R`. -/
theorem ipaCommit_fold {G : Type*} [AddCommGroup G] [Module (ZMod r) G] {m : ℕ}
    (x : ZMod r) (hx : x ≠ 0) (g h : Fin (m + m) → G) (u : G)
    (a b : Fin (m + m) → ZMod r) :
    ipaCommit (foldG x g) (foldH x h) u (foldA x a) (foldB x b) =
      ipaCommit g h u a b + x ^ 2 • ipaL g h u a b + (x⁻¹) ^ 2 • ipaR g h u a b := by
  unfold ipaCommit
  rw [ip_fold x hx a b]
  unfold foldG foldH foldA foldB ipaL ipaR
  rw [sum_half (fun i => a i • g i), sum_half (fun i => b i • h i)]
  have hA : ∑ i : Fin m, (x * halfL a i + x⁻¹ * halfR a i) • (x⁻¹ • halfL g i + x • halfR g i) =
      (∑ i, halfL a i • halfL g i) + x ^ 2 • (∑ i, halfL a i • halfR g i) +
        (x⁻¹) ^ 2 • (∑ i, halfR a i • halfL g i) + (∑ i, halfR a i • halfR g i) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact fold_smul_a x hx (halfL a i) (halfR a i) (halfL g i) (halfR g i)
  have hB : ∑ i : Fin m, (x⁻¹ * halfL b i + x * halfR b i) • (x • halfL h i + x⁻¹ • halfR h i) =
      (∑ i, halfL b i • halfL h i) + (x⁻¹) ^ 2 • (∑ i, halfL b i • halfR h i) +
        x ^ 2 • (∑ i, halfR b i • halfL h i) + (∑ i, halfR b i • halfR h i) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact fold_smul_b x hx (halfL b i) (halfR b i) (halfL h i) (halfR h i)
  rw [hA, hB]
  simp only [smul_add, smul_sum, Finset.smul_sum, smul_smul]
  rw [add_smul, add_smul]
  simp only [halfL, halfR]
  abel

/-- A folding state: vectors of length `n` over `ZMod r` and generators in `G`. -/
structure FState (r : ℕ) (G : Type*) [AddCommGroup G] [Module (ZMod r) G] (n : ℕ) where
  g : Fin n → G
  h : Fin n → G
  a : Fin n → ZMod r
  b : Fin n → ZMod r

/-- Cast a state along an equality of lengths. -/
noncomputable def FState.cast {G : Type*} [AddCommGroup G] [Module (ZMod r) G] {n n' : ℕ}
    (h : n = n') (st : FState r G n) : FState r G n' :=
  h ▸ st

/-- One IPA round on a state of length `m + m` with challenge `x`. -/
noncomputable def ipaRound {G : Type*} [AddCommGroup G] [Module (ZMod r) G] {m : ℕ}
    (x : ZMod r) (st : FState r G (m + m)) : FState r G m :=
  { g := foldG x st.g, h := foldH x st.h, a := foldA x st.a, b := foldB x st.b }

/-- **Single-round commitment identity for states**. -/
theorem round_commit {G : Type*} [AddCommGroup G] [Module (ZMod r) G] {m : ℕ}
    (x : ZMod r) (hx : x ≠ 0) (u : G) (st : FState r G (m + m)) :
    ipaCommit (ipaRound x st).g (ipaRound x st).h u (ipaRound x st).a (ipaRound x st).b =
      ipaCommit st.g st.h u st.a st.b + x ^ 2 • ipaL st.g st.h u st.a st.b +
        (x⁻¹) ^ 2 • ipaR st.g st.h u st.a st.b :=
  ipaCommit_fold x hx st.g st.h u st.a st.b

/-- **Recursive k-round IPA prover**: `k` rounds on a state of length `2^k * m` with
challenges `xs : Fin k → ZMod r`, yielding a state of length `m`. -/
noncomputable def ipaRun {G : Type*} [AddCommGroup G] [Module (ZMod r) G] :
    ∀ (k m : ℕ), FState r G (2 ^ k * m) → (Fin k → ZMod r) → FState r G m
  | 0, m, st, _ => FState.cast (by simp : 2 ^ 0 * m = m) st
  | k + 1, m, st, xs =>
      ipaRun k m
        (ipaRound (xs 0) (FState.cast (by ring : 2 ^ (k + 1) * m = 2 ^ k * m + 2 ^ k * m) st))
        (fun i => xs i.succ)

/-- Commitment invariance under the length cast. -/
theorem cast_commit {G : Type*} [AddCommGroup G] [Module (ZMod r) G] {n n' : ℕ}
    (h : n = n') (st : FState r G n) (u : G) :
    ipaCommit (FState.cast h st).g (FState.cast h st).h u (FState.cast h st).a (FState.cast h st).b =
      ipaCommit st.g st.h u st.a st.b := by
  subst h
  rfl

/-- Total contribution of the cross terms in the recursive `k`-round IPA. -/
noncomputable def roundContrib {G : Type*} [AddCommGroup G] [Module (ZMod r) G] :
    ∀ (k m : ℕ), FState r G (2 ^ k * m) → (Fin k → ZMod r) → G → G
  | 0, m, st, _, u => 0
  | k + 1, m, st, xs, u =>
      let stc := FState.cast (by ring : 2 ^ (k + 1) * m = 2 ^ k * m + 2 ^ k * m) st
      let st1 := ipaRound (xs 0) stc
      xs 0 ^ 2 • ipaL stc.g stc.h u stc.a stc.b + (xs 0)⁻¹ ^ 2 • ipaR stc.g stc.h u stc.a stc.b +
        roundContrib k m st1 (fun i => xs i.succ) u

/-- **Recursive k-round IPA completeness**: after `k` rounds on a state of length `2^k * m`
with nonzero challenges, the final commitment equals the initial commitment plus the sum of
the scaled cross-term contributions. -/
theorem ipaRun_commit {G : Type*} [AddCommGroup G] [Module (ZMod r) G] :
    ∀ (k m : ℕ) (st : FState r G (2 ^ k * m)) (xs : Fin k → ZMod r),
      (∀ i, xs i ≠ 0) → ∀ u : G,
      ipaCommit (ipaRun k m st xs).g (ipaRun k m st xs).h u (ipaRun k m st xs).a
          (ipaRun k m st xs).b =
        ipaCommit st.g st.h u st.a st.b + roundContrib k m st xs u
  | 0, m, st, xs, hx, u => by
      simp only [ipaRun, roundContrib]
      rw [cast_commit]
      abel
  | k + 1, m, st, xs, hx, u => by
      have h0 : xs 0 ≠ 0 := hx 0
      set stc : FState r G (2 ^ k * m + 2 ^ k * m) :=
        FState.cast (by ring : 2 ^ (k + 1) * m = 2 ^ k * m + 2 ^ k * m) st with hstc
      set st1 : FState r G (2 ^ k * m) := ipaRound (xs 0) stc with hst1
      have hxs : ∀ i : Fin k, (fun j : Fin k => xs j.succ) i ≠ 0 :=
        fun i => hx i.succ
      have ih := ipaRun_commit k m st1 (fun i => xs i.succ) hxs u
      have hstep : ipaCommit st1.g st1.h u st1.a st1.b =
          ipaCommit st.g st.h u st.a st.b +
            xs 0 ^ 2 • ipaL stc.g stc.h u stc.a stc.b +
            (xs 0)⁻¹ ^ 2 • ipaR stc.g stc.h u stc.a stc.b := by
        rw [hst1]
        have h := round_commit (xs 0) h0 u stc
        rw [hstc, cast_commit] at h
        exact h
      have hrun : ipaRun (k + 1) m st xs = ipaRun k m st1 (fun i => xs i.succ) := rfl
      rw [hrun, ih, hstep]
      simp only [roundContrib, hstc, hst1]
      abel

end IPA
