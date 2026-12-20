import Mathlib

/-!
# T-2474 (partial): Schnorr adaptor signatures, scriptless atomic swaps, and PTLC cascades

Over a prime `r` and any `[AddCommGroup M] [Module (ZMod r) M]`:
* adaptor pre-signature completeness, witness extraction, pre/completed equivalence;
* two-transcript special-soundness ECDLP extraction;
* zero-distance pre-signature HVZK;
* 2-party scriptless atomic swap fairness;
* n-hop decorrelated PTLC backward cascade settlement.
-/

open Finset

namespace Adaptor

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {M : Type*} [AddCommGroup M] [Module (ZMod r) M]

/-- Schnorr verification predicate: `s • P = R + c • Q`. -/
def schValid (P Q R : M) (c s : ZMod r) : Prop := s • P = R + c • Q

/-- Pre-signature validity: `s̃ • P = R + c • Q`. -/
def preValid (P Q R : M) (c st : ZMod r) : Prop := st • P = R + c • Q

/-- Completed (adapted) signature validity: `s • P = (R + T) + c • Q`. -/
def adaptValid (P Q R T : M) (c s : ZMod r) : Prop := s • P = (R + T) + c • Q

/-- **Adaptation completeness**: if `s̃` is a valid pre-signature for `(R, c)` and `T = t • P`,
then `s = s̃ + t` is a valid completed signature for `(R + T, c)`. -/
theorem adapt_complete (P Q R T : M) (c st t : ZMod r) (hT : T = t • P)
    (h : preValid P Q R c st) : adaptValid P Q R T c (st + t) := by
  unfold preValid at h
  unfold adaptValid
  rw [add_smul, h, hT]
  abel

/-- **Witness extraction**: from a valid pre-signature `(R, s̃)` and a valid completed
signature `(R + T, s)` the difference `s - s̃` is a discrete-log witness for `T`. -/
theorem witness_extract (P Q R T : M) (c st s : ZMod r)
    (hpre : preValid P Q R c st) (hcomp : adaptValid P Q R T c s) :
    (s - st) • P = T := by
  unfold preValid at hpre
  unfold adaptValid at hcomp
  rw [sub_smul, hcomp, hpre]
  abel

/-- If `s = s̃ + t` then `s - s̃ = t` exactly. -/
theorem witness_eq (st s t : ZMod r) (h : s = st + t) : s - st = t := by
  rw [h]; ring

/-- **Pre-signature / completed-signature equivalence** (1-to-1 given `t` with `T = t • P`):
`s̃` is a valid pre-signature for `(R, c)` iff `s̃ + t` is a valid completed signature for
`(R + T, c)`. -/
theorem pre_completed_equiv (P Q R T : M) (c st t : ZMod r) (hT : T = t • P) :
    preValid P Q R c st ↔ adaptValid P Q R T c (st + t) := by
  constructor
  · exact adapt_complete P Q R T c st t hT
  · intro h
    unfold preValid
    unfold adaptValid at h
    rw [add_smul, hT] at h
    have : st • P = (R + t • P + c • Q) - t • P := by rw [← h]; abel
    rw [this]
    abel

/-- **Two-transcript special-soundness ECDLP extraction**: two valid Schnorr transcripts
`(c₁, s₁)`, `(c₂, s₂)` on the same `R` with `c₁ ≠ c₂` (and `r • Q = 0`) extract
`x* = (s₁ − s₂)/(c₁ − c₂)` with `x* • P = Q`. -/
theorem two_transcript_extract (P Q R : M) (c1 s1 c2 s2 : ZMod r)
    (hQ : r • Q = 0) (hne : c1 ≠ c2)
    (h1 : schValid P Q R c1 s1) (h2 : schValid P Q R c2 s2) :
    ((s1 - s2) / (c1 - c2)) • P = Q := by
  unfold schValid at h1 h2
  have hsub : (s1 - s2) • P = (c1 - c2) • Q := by
    rw [sub_smul, sub_smul, h1, h2]
    abel
  have hc : c1 - c2 ≠ 0 := sub_ne_zero.mpr hne
  calc ((s1 - s2) / (c1 - c2)) • P = ((c1 - c2)⁻¹ * (s1 - s2)) • P := by
        rw [div_eq_mul_inv, mul_comm]
    _ = (c1 - c2)⁻¹ • ((s1 - s2) • P) := by rw [mul_smul]
    _ = (c1 - c2)⁻¹ • ((c1 - c2) • Q) := by rw [hsub]
    _ = ((c1 - c2)⁻¹ * (c1 - c2)) • Q := by rw [smul_smul]
    _ = Q := by rw [inv_mul_cancel₀ hc, one_smul]

/-- **Zero-distance pre-signature HVZK**: for `Q = x • P`, the real pre-signature transcript
`(R, s) = (k • P, k + c x)` and the simulator `(s • P − c • Q, s)` have identical acceptance
counts for every distinguisher `D`, i.e. statistical distance exactly 0. -/
theorem hvzk_zero_distance (P Q : M) (x c : ZMod r) (hQ : Q = x • P)
    (D : M × ZMod r → Bool) :
    |(((Finset.univ.filter (fun k : ZMod r => D (k • P, k + c * x) = true)).card : ℚ) /
        (r : ℚ)) -
     (((Finset.univ.filter (fun s : ZMod r => D (s • P - c • Q, s) = true)).card : ℚ) /
        (r : ℚ))| = 0 := by
  have hcard : (Finset.univ.filter (fun k : ZMod r => D (k • P, k + c * x) = true)).card =
      (Finset.univ.filter (fun s : ZMod r => D (s • P - c • Q, s) = true)).card := by
    refine Finset.card_bij (fun k _ => k + c * x) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hpt : (k + c * x) • P - c • Q = k • P := by
        rw [hQ, add_smul, smul_smul, add_sub_cancel_right]
      rw [hpt]
      exact hk
    · intro k1 _ k2 _ h
      exact add_right_cancel h
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨s - c * x, ?_, by ring⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsp : (s - c * x) • P = s • P - c • Q := by
        rw [sub_smul, hQ, smul_smul]
      have hsc : s - c * x + c * x = s := by ring
      rw [hsp, hsc]
      exact hs
  rw [hcard, sub_self, abs_zero]

/-- **2-party scriptless atomic swap fairness**: Alice's valid completed signature on Chain A
deterministically yields `t_rec = s_A − s̃_A` with `[t_rec]P = T`, and Bob's pre-signature
`s̃_B` on Chain B becomes a valid completed signature `s_B = s̃_B + t_rec`. -/
theorem atomic_swap_fairness (P QA QB RA RB T : M) (cA cB stA stB sA : ZMod r)
    (hpreA : preValid P QA RA cA stA) (hpreB : preValid P QB RB cB stB)
    (hcompA : adaptValid P QA RA T cA sA) :
    let t_rec := sA - stA
    t_rec • P = T ∧ adaptValid P QB RB T cB (stB + t_rec) ∧ (stB + t_rec) - stB = t_rec := by
  intro t_rec
  have hT : t_rec • P = T := witness_extract P QA RA T cA stA sA hpreA hcompA
  refine ⟨hT, ?_, by ring⟩
  exact adapt_complete P QB RB T cB stB t_rec hT.symm hpreB

/-- **n-hop decorrelated PTLC backward cascade**: with adaptor points
`T_k = T_0 + Σ_{j<k} [δ_j]P`, a final-hop witness `t_n` with `t_n • P = T_n` yields for every
hop `k ≤ n` the witness `t_k = t_n − Σ_{j=k}^{n−1} δ_j` with `t_k • P = T_k`. -/
theorem ptlc_cascade (n : ℕ) (P : M) (δ : ℕ → ZMod r) (t0 tn : ZMod r)
    (hTn : tn • P = t0 • P + (∑ j ∈ Finset.range n, δ j) • P) :
    ∀ k ≤ n, (tn - ∑ j ∈ Finset.Ico k n, δ j) • P
      = t0 • P + (∑ j ∈ Finset.range k, δ j) • P := by
  intro k hk
  have hsplit : (∑ j ∈ Finset.range n, δ j)
      = (∑ j ∈ Finset.range k, δ j) + ∑ j ∈ Finset.Ico k n, δ j := by
    rw [← Finset.sum_range_add_sum_Ico _ hk]
  rw [sub_smul, hTn, hsplit, add_smul]
  abel

end Adaptor
