import Mathlib

/-!
# OPRF-VOPRF.3: RFC 9497 POPRF Key-Tweaking, Tweaked DLEQ Soundness & Exact Domain Separation

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) accompanying `verify_t8082.py`:

1. `poprf_unblind_exact`: for nonzero blind `b` and nonzero tweaked key
   `t = k + m` in `ZMod r` (`r` prime), given `M = b • P` and `Z = t⁻¹ • M`,
   proves both `b⁻¹ • Z = t⁻¹ • P` (exact POPRF unblinding) and `t • Z = M`
   (inverted DLEQ relation).
2. `poprf_tweaked_dleq_complete`: for `K = k • G`, `K_info = K + m • G`,
   `t = k + m`, `t • Z = M`, and `s = w - c * t`, proves `K_info = t • G`,
   `s • G + c • K_info = w • G`, and `s • Z + c • M = w • Z`.
3. `poprf_domain_separation`: for a free generator `G` (`c • G = 0 → c = 0`),
   nonzero input `P = a • G` (`a ≠ 0`), and distinct metadata tweaks `m₁ ≠ m₂`
   with `k + m₁ ≠ 0` and `k + m₂ ≠ 0`, proves
   `(k + m₁)⁻¹ • P ≠ (k + m₂)⁻¹ • P` (100% domain separation).
4. `poprf_dleq_special_sound`: 2-challenge special soundness for the tweaked
   POPRF DLEQ proof, extracting `t* = (s₁ - s₂) * (c₂ - c₁)⁻¹` with
   `K_info = t* • G` and `M = t* • Z`, and `t* ≠ 0 → Z = (t*)⁻¹ • M`.
-/

namespace PoprfTweakedDleq

section PoprfGroup

variable {r : ℕ} [Fact r.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod r) E]

/-- **RFC 9497 POPRF unblinding exactness & inverted DLEQ relation**:
for `t = k + m ≠ 0`, `b ≠ 0`, `M = b • P`, and `Z = t⁻¹ • M`, we have
`b⁻¹ • Z = t⁻¹ • P` and `t • Z = M`. -/
theorem poprf_unblind_exact (k m b : ZMod r) (P M Z : E)
    (ht : k + m ≠ 0) (hb : b ≠ 0)
    (hM : M = b • P) (hZ : Z = (k + m)⁻¹ • M) :
    b⁻¹ • Z = (k + m)⁻¹ • P ∧ (k + m) • Z = M := by
  constructor
  · rw [hZ, hM, smul_smul, smul_smul]
    have hcoef : b⁻¹ * (k + m)⁻¹ * b = (k + m)⁻¹ := by
      field_simp [hb, ht]
    rw [hcoef]
  · rw [hZ, smul_smul, mul_inv_cancel₀ ht, one_smul]

/-- **RFC 9497 POPRF tweaked Chaum–Pedersen DLEQ completeness**:
against tweaked public key `K_info = K + m • G = (k + m) • G` and inverted pair
`(Z, M = (k + m) • Z)`, response `s = w - c * (k + m)` satisfies both verifier
equations `s • G + c • K_info = w • G` and `s • Z + c • M = w • Z`. -/
theorem poprf_tweaked_dleq_complete (G K K_info M Z : E) (k m w c s : ZMod r)
    (hK : K = k • G) (hKinfo : K_info = K + m • G)
    (hrel : (k + m) • Z = M) (hs : s = w - c * (k + m)) :
    K_info = (k + m) • G ∧
    s • G + c • K_info = w • G ∧
    s • Z + c • M = w • Z := by
  have hKi : K_info = (k + m) • G := by
    rw [hKinfo, hK, add_smul]
  refine ⟨hKi, ?_, ?_⟩
  · rw [hs, hKi, sub_smul, mul_smul, sub_add_cancel]
  · rw [hs, ← hrel, sub_smul, mul_smul, sub_add_cancel]

/-- **Exact POPRF domain separation**:
for a free generator `G`, nonzero input `P = a • G` (`a ≠ 0`), and distinct
tweaks `m₁ ≠ m₂` with `k + m₁ ≠ 0` and `k + m₂ ≠ 0`, the two POPRF outputs
`(k + m₁)⁻¹ • P` and `(k + m₂)⁻¹ • P` are strictly distinct. -/
theorem poprf_domain_separation (G P : E) (k m₁ m₂ a : ZMod r)
    (hfree : ∀ c : ZMod r, c • G = 0 → c = 0)
    (ha : a ≠ 0) (hP : P = a • G)
    (ht1 : k + m₁ ≠ 0) (ht2 : k + m₂ ≠ 0) (hm_ne : m₁ ≠ m₂) :
    (k + m₁)⁻¹ • P ≠ (k + m₂)⁻¹ • P := by
  intro heq
  rw [hP, smul_smul, smul_smul] at heq
  have hz : ((k + m₁)⁻¹ * a - (k + m₂)⁻¹ * a) • G = 0 := by
    rw [sub_smul, heq, sub_self]
  have h0 : (k + m₁)⁻¹ * a - (k + m₂)⁻¹ * a = 0 := hfree _ hz
  have hinv_eq : (k + m₁)⁻¹ = (k + m₂)⁻¹ := by
    have hmul : ((k + m₁)⁻¹ - (k + m₂)⁻¹) * a = 0 := by linear_combination h0
    have hsub := (mul_eq_zero.mp hmul).resolve_right ha
    linear_combination hsub
  have ht_eq : k + m₁ = k + m₂ := by
    have h1 := congrArg Inv.inv hinv_eq
    simpa [inv_inv] using h1
  have hm_eq : m₁ = m₂ := by linear_combination ht_eq
  exact hm_ne hm_eq

/-- **POPRF tweaked DLEQ 2-challenge special soundness**:
two accepting transcripts `(c₁, s₁)` and `(c₂, s₂)` with `c₁ ≠ c₂` sharing
`(t₂, t₃)` extract `t* = (s₁ - s₂) * (c₂ - c₁)⁻¹` satisfying `K_info = t* • G`,
`M = t* • Z`, and `t* ≠ 0 → Z = (t*)⁻¹ • M`. -/
theorem poprf_dleq_special_sound (G K_info M Z t₂ t₃ : E)
    (c₁ c₂ s₁ s₂ : ZMod r) (hne : c₁ ≠ c₂)
    (h1g : s₁ • G + c₁ • K_info = t₂) (h2g : s₂ • G + c₂ • K_info = t₂)
    (h1z : s₁ • Z + c₁ • M = t₃) (h2z : s₂ • Z + c₂ • M = t₃) :
    let t_star : ZMod r := (s₁ - s₂) * (c₂ - c₁)⁻¹
    K_info = t_star • G ∧ M = t_star • Z ∧ (t_star ≠ 0 → Z = t_star⁻¹ • M) := by
  intro t_star
  have hcd : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hKi : K_info = t_star • G := by
    have hdiff : (c₂ - c₁) • K_info = (s₁ - s₂) • G := by
      have hsub : (s₁ • G + c₁ • K_info) - (s₂ • G + c₂ • K_info) = 0 := by
        rw [h1g, h2g, sub_self]
      rw [sub_smul, sub_smul]
      calc
        c₂ • K_info - c₁ • K_info =
            (s₁ • G - s₂ • G) - ((s₁ • G + c₁ • K_info) - (s₂ • G + c₂ • K_info)) := by abel
        _ = (s₁ • G - s₂ • G) - 0 := by rw [hsub]
        _ = s₁ • G - s₂ • G := by abel
    have hinv := congrArg (fun x : E => (c₂ - c₁)⁻¹ • x) hdiff
    rw [smul_smul, inv_mul_cancel₀ hcd, one_smul, smul_smul, mul_comm] at hinv
    exact hinv
  have hM : M = t_star • Z := by
    have hdiff : (c₂ - c₁) • M = (s₁ - s₂) • Z := by
      have hsub : (s₁ • Z + c₁ • M) - (s₂ • Z + c₂ • M) = 0 := by
        rw [h1z, h2z, sub_self]
      rw [sub_smul, sub_smul]
      calc
        c₂ • M - c₁ • M =
            (s₁ • Z - s₂ • Z) - ((s₁ • Z + c₁ • M) - (s₂ • Z + c₂ • M)) := by abel
        _ = (s₁ • Z - s₂ • Z) - 0 := by rw [hsub]
        _ = s₁ • Z - s₂ • Z := by abel
    have hinv := congrArg (fun x : E => (c₂ - c₁)⁻¹ • x) hdiff
    rw [smul_smul, inv_mul_cancel₀ hcd, one_smul, smul_smul, mul_comm] at hinv
    exact hinv
  refine ⟨hKi, hM, ?_⟩
  intro ht_ne
  rw [hM, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]

end PoprfGroup

end PoprfTweakedDleq
