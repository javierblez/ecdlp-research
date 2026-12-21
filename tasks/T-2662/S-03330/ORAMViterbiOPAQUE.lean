import Mathlib

/-!
# Path ORAM (CCS 2013) Tree-Path Invariant, Viterbi (1967) Convolutional Trellis DP Optimality,
# & OPAQUE (RFC 9807 / EUROCRYPT 2018) OPRF-3DH Asymmetric PAKE in Lean 4 + Mathlib

Self-contained machine-checked formalization of three foundational systems, coding, and
authentication constructions:

1. **Path ORAM (Stefanov-van Dijk-Shi-Fletcher-Ren-Yu-Devadas, CCS 2013)**:
   - **Shared-Ancestor Upward Closure (`path_oram_lca_shared`)**: if two leaves `ℓ1, ℓ2` share
     an ancestor at height `d` (`ℓ1 / 2^d = ℓ2 / 2^d`), they share EVERY ancestor at every
     higher height `d + k` (`ℓ1 / 2^(d + k) = ℓ2 / 2^(d + k)`).
   - **Universal Root Intersection (`path_oram_root_universal`)**: every leaf `ℓ < 2^L` has
     depth-`L` ancestor `0` (the root bucket), so all leaf paths intersect at the root.
   - **Path-ORAM Eviction Invariant Preservation (`path_oram_eviction_invariant`)**: if block `a`
     with position-map leaf `ℓa` is placed into bucket `v = ℓ_evict / 2^d` only when the
     Path-ORAM eviction predicate `ℓ_evict / 2^d = ℓa / 2^d` holds (`d ≤ L`), then `v` lies on
     `P(ℓa)`, and any upward re-placement (`d' = d + k`) also preserves membership on `P(ℓa)`.

2. **Viterbi (IEEE TIT 1967) Convolutional Trellis Dynamic-Programming Optimality**:
   - **DP Lower Bound (`viterbi_dp_lower_bound`)**: for any trellis edge-weight function
     `w : ℕ → S → S → ℕ` and any Viterbi DP table satisfying `dp 0 s = init s` and
     `dp (t + 1) s' ≤ dp t s + w t s s'`, EVERY state sequence `σ : ℕ → S` satisfies
     `dp T (σ T) ≤ init (σ 0) + trellisCost w T σ`.
   - **Traceback Attainability (`viterbi_dp_attained`)**: if every transition attains the
     minimum (`∃ s_prev, dp (t + 1) s' = dp t s_prev + w t s_prev s'`), then for every terminal
     state `sT` there exists a traceback path `σ` with `σ T = sT` achieving
     `init (σ 0) + trellisCost w T σ = dp T sT`.
   - **Global Viterbi Optimality (`viterbi_global_optimality`)**: the traceback path has total
     metric `≤` EVERY path through the trellis terminating at `sT`!

3. **OPAQUE (Jarecki-Krawczyk-Xu EUROCRYPT 2018 / RFC 9807) Asymmetric PAKE**:
   - **2HashDH OPRF Exact Unblinding (`opaque_oprf_unblind_exact`)**: over any prime-order group
     modeled as `[Module F G]` with `[Field F]`, for any nonzero blinding scalar `r ≠ 0`,
     unblinding the server OPRF evaluation yields `r⁻¹ • (k • (r • H_pwd)) = k • H_pwd`.
   - **OPAQUE 3DH Mutual Key Agreement (`opaque_3dh_key_agreement_exact`)**: client and server
     derive identical triples `(c_e • S_e, c_e • S_s, c_s • S_e) = (s_e • C_e, s_s • C_e, s_e • C_s)`.

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace ORAMViterbiOPAQUE

/-! ### Section 1: Path ORAM (CCS 2013) Tree-Path Invariant -/

/-- **Path ORAM Shared-Ancestor Upward Closure**:
    if leaves `ℓ1` and `ℓ2` share an ancestor at height `d` (`ℓ1 / 2^d = ℓ2 / 2^d`),
    then they share EVERY higher ancestor `ℓ1 / 2^(d + k) = ℓ2 / 2^(d + k)`. -/
theorem path_oram_lca_shared (ℓ1 ℓ2 d k : ℕ) (h : ℓ1 / 2 ^ d = ℓ2 / 2 ^ d) :
    ℓ1 / 2 ^ (d + k) = ℓ2 / 2 ^ (d + k) := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

/-- **Path ORAM Universal Root Intersection**:
    every leaf `ℓ < 2 ^ L` reaches the root bucket `0` at depth `L` (`ℓ / 2 ^ L = 0`). -/
theorem path_oram_root_universal (L ℓ : ℕ) (hℓ : ℓ < 2 ^ L) :
    ℓ / 2 ^ L = 0 :=
  Nat.div_eq_of_lt hℓ

/-- A bucket `(d, idx)` at level `d ≤ L` lies on the tree path `P(ℓ)` iff `idx = ℓ / 2^d`. -/
def onTreePath (L ℓ d idx : ℕ) : Prop :=
  d ≤ L ∧ idx = ℓ / 2 ^ d

/-- **Path ORAM Eviction Invariant Preservation**:
    if block `a` mapped to leaf `ℓa` is evicted into bucket `(d, ℓ_evict / 2^d)` along
    eviction path `P(ℓ_evict)` only when `ℓ_evict / 2^d = ℓa / 2^d` (with `d ≤ L`), then:
    1. the bucket `(d, ℓ_evict / 2^d)` lies on `P(ℓa)`, AND
    2. for ANY higher level `d + k ≤ L`, the ancestor bucket `(d + k, ℓ_evict / 2^(d + k))`
       ALSO lies on `P(ℓa)`! -/
theorem path_oram_eviction_invariant (L ℓa ℓ_evict d : ℕ) (hd : d ≤ L)
    (hmatch : ℓ_evict / 2 ^ d = ℓa / 2 ^ d) :
    onTreePath L ℓa d (ℓ_evict / 2 ^ d) ∧
    ∀ k : ℕ, d + k ≤ L → onTreePath L ℓa (d + k) (ℓ_evict / 2 ^ (d + k)) := by
  refine ⟨⟨hd, hmatch⟩, fun k hdk => ⟨hdk, path_oram_lca_shared ℓ_evict ℓa d k hmatch⟩⟩

/-! ### Section 2: Viterbi (IEEE TIT 1967) Convolutional Trellis DP Optimality -/

/-- Accumulated branch metric along a state path `σ : ℕ → S` over `T` trellis transitions. -/
def trellisCost {S : Type*} (w : ℕ → S → S → ℕ) : ℕ → (ℕ → S) → ℕ
  | 0, _ => 0
  | t + 1, σ => trellisCost w t σ + w t (σ t) (σ (t + 1))

private lemma trellisCost_congr {S : Type*} (w : ℕ → S → S → ℕ) :
    ∀ (T : ℕ) (σ1 σ2 : ℕ → S), (∀ i ≤ T, σ1 i = σ2 i) → trellisCost w T σ1 = trellisCost w T σ2
  | 0, _, _, _ => rfl
  | t + 1, σ1, σ2, h => by
    unfold trellisCost
    rw [trellisCost_congr w t σ1 σ2 (fun i hi => h i (Nat.le_succ_of_le hi)),
        h t (Nat.le_succ t), h (t + 1) (le_refl _)]

/-- **Viterbi DP Lower Bound**:
    if `dp 0 s = init s` and `dp (t + 1) s' ≤ dp t s + w t s s'` for all `t, s, s'`, then
    for EVERY trellis path `σ : ℕ → S`, `dp T (σ T) ≤ init (σ 0) + trellisCost w T σ`. -/
theorem viterbi_dp_lower_bound {S : Type*} (init : S → ℕ) (w : ℕ → S → S → ℕ)
    (dp : ℕ → S → ℕ) (h0 : ∀ s, dp 0 s = init s)
    (hstep : ∀ t s s', dp (t + 1) s' ≤ dp t s + w t s s') :
    ∀ (T : ℕ) (σ : ℕ → S), dp T (σ T) ≤ init (σ 0) + trellisCost w T σ
  | 0, σ => by simp [trellisCost, h0]
  | t + 1, σ => by
    have ih := viterbi_dp_lower_bound init w dp h0 hstep t σ
    have hs := hstep t (σ t) (σ (t + 1))
    unfold trellisCost
    omega

/-- **Viterbi Traceback Attainability**:
    if `dp 0 s = init s` and every state `(t + 1, s')` has a predecessor `s_prev` attaining
    `dp (t + 1) s' = dp t s_prev + w t s_prev s'`, then for EVERY `T` and terminal state `sT`,
    there exists a traceback path `σ` with `σ T = sT` achieving `init (σ 0) + trellisCost w T σ = dp T sT`. -/
theorem viterbi_dp_attained {S : Type*} (init : S → ℕ) (w : ℕ → S → S → ℕ)
    (dp : ℕ → S → ℕ) (h0 : ∀ s, dp 0 s = init s)
    (hmin : ∀ t s', ∃ s_prev, dp (t + 1) s' = dp t s_prev + w t s_prev s') :
    ∀ (T : ℕ) (sT : S), ∃ σ : ℕ → S, σ T = sT ∧ init (σ 0) + trellisCost w T σ = dp T sT
  | 0, sT => ⟨fun _ => sT, rfl, by simp [trellisCost, h0]⟩
  | t + 1, sT => by
    rcases hmin t sT with ⟨s_prev, hprev⟩
    rcases viterbi_dp_attained init w dp h0 hmin t s_prev with ⟨σ, hσT, hcost⟩
    refine ⟨fun i => if i = t + 1 then sT else σ i, by simp, ?_⟩
    have h0eq : (if (0 : ℕ) = t + 1 then sT else σ 0) = σ 0 := by simp
    have hteq : (if t = t + 1 then sT else σ t) = s_prev := by
      simp [hσT]
    have ht1eq : (if t + 1 = t + 1 then sT else σ (t + 1)) = sT := by simp
    have hcongr : trellisCost w t (fun i => if i = t + 1 then sT else σ i) = trellisCost w t σ := by
      refine trellisCost_congr w t _ σ fun i hi => ?_
      have hne : i ≠ t + 1 := by omega
      simp [hne]
    unfold trellisCost
    dsimp only
    rw [h0eq, hcongr, hteq, ht1eq]
    omega

/-- **Global Viterbi Convolutional Trellis Optimality**:
    for ANY Viterbi DP table satisfying the Bellman optimality recurrence, every terminal state
    `sT` has a traceback path `σ*` (`σ* T = sT`) whose total path cost is `≤` EVERY trellis path
    `σ` ending at `sT`! -/
theorem viterbi_global_optimality {S : Type*} (init : S → ℕ) (w : ℕ → S → S → ℕ)
    (dp : ℕ → S → ℕ) (h0 : ∀ s, dp 0 s = init s)
    (hstep : ∀ t s s', dp (t + 1) s' ≤ dp t s + w t s s')
    (hmin : ∀ t s', ∃ s_prev, dp (t + 1) s' = dp t s_prev + w t s_prev s')
    (T : ℕ) (sT : S) :
    ∃ σ_opt : ℕ → S, σ_opt T = sT ∧
      ∀ σ : ℕ → S, σ T = sT →
        init (σ_opt 0) + trellisCost w T σ_opt ≤ init (σ 0) + trellisCost w T σ := by
  rcases viterbi_dp_attained init w dp h0 hmin T sT with ⟨σ_opt, hoptT, hoptCost⟩
  refine ⟨σ_opt, hoptT, fun σ hσT => ?_⟩
  have hlb := viterbi_dp_lower_bound init w dp h0 hstep T σ
  rw [hσT] at hlb
  omega

/-! ### Section 3: OPAQUE (RFC 9807 / EUROCRYPT 2018) OPRF-3DH Asymmetric PAKE -/

/-- **OPAQUE / RFC 9497 2HashDH OPRF Exact Unblinding**:
    in any prime-order group modeled as `[Module F G]` (`[Field F]`), blinding `H_pwd : G`
    by nonzero `r : F`, evaluating server key `k : F`, and unblinding by `r⁻¹` yields
    EXACTLY **`k • H_pwd`**! -/
theorem opaque_oprf_unblind_exact {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (H_pwd : G) (r k : F) (hr : r ≠ 0) :
    r⁻¹ • (k • (r • H_pwd)) = k • H_pwd := by
  rw [smul_smul, smul_smul]
  congr 1
  field_simp [hr]

/-- **OPAQUE (RFC 9807) 3DH Authenticated Key Agreement Exactness**:
    given client static/ephemeral keys `(c_s, c_e)` (`C_s = c_s • P`, `C_e = c_e • P`) and
    server static/ephemeral keys `(s_s, s_e)` (`S_s = s_s • P`, `S_e = s_e • P`), all three
    Diffie-Hellman components of OPAQUE-3DH match identically between client and server! -/
theorem opaque_3dh_key_agreement_exact {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (P : G) (c_s c_e s_s s_e : F) :
    let C_s : G := c_s • P
    let C_e : G := c_e • P
    let S_s : G := s_s • P
    let S_e : G := s_e • P
    c_e • S_e = s_e • C_e ∧ c_e • S_s = s_s • C_e ∧ c_s • S_e = s_e • C_s := by
  intro C_s C_e S_s S_e
  dsimp only [C_s, C_e, S_s, S_e]
  refine ⟨?_, ?_, ?_⟩ <;> rw [smul_smul, smul_smul, mul_comm]

end ORAMViterbiOPAQUE
