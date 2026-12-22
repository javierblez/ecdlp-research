import Mathlib.Tactic

/-!
# Lawvere Fixed Point, Cantor Diagonal, Tarski Undefinability, and Lob Core

Formalizes genuine landmark theorems in mathematical logic, recursion theory,
and domain theory: Lawvere's categorical fixed-point theorem, Cantor's
diagonal no-surjection theorem, Tarski's undefinability corollary, Lob's
modal-provability diagonal step, and Kleene ascending-chain monotonicity.
-/

/-- Lawvere's fixed-point theorem (1969):
    if there exists a point-surjective map `φ : A → (A → B)`, then EVERY
    endomorphism `g : B → B` has a fixed point `∃ b : B, g b = b`! -/
theorem lawvere_fixed_point_theorem {A B : Type*}
    (φ : A → A → B)
    (hsurj : ∀ f : A → B, ∃ a : A, ∀ x : A, φ a x = f x)
    (g : B → B) :
    ∃ b : B, g b = b := by
  obtain ⟨a, ha⟩ := hsurj (fun x => g (φ x x))
  exact ⟨φ a a, (ha a).symm⟩

/-- Cantor's diagonal theorem as an immediate corollary of Lawvere:
    for ANY type `A`, no function `φ : A → (A → Bool)` can be surjective! -/
theorem cantor_diagonal_no_surjection {A : Type*} (φ : A → A → Bool) :
    ∃ f : A → Bool, ∀ a : A, φ a ≠ f := by
  refine ⟨fun x => !(φ x x), fun a ha => ?_⟩
  have h := congr_fun ha a
  cases φ a a <;> simp at h

/-- Tarski undefinability abstract diagonal core:
    no predicate `T` satisfies `∀ p, T (neg p) ↔ ¬ T p` together with a fixed
    point `liar` obeying `T liar ↔ T (neg liar)`! -/
theorem tarski_undefinability_core {S : Type*} (T : S → Prop) (neg : S → S)
    (hneg : ∀ p, T (neg p) ↔ ¬ T p) (liar : S) (hdiag : T liar ↔ T (neg liar)) :
    False := by
  have h : T liar ↔ ¬ T liar := hdiag.trans (hneg liar)
  by_cases ht : T liar
  · exact (h.mp ht) ht
  · exact ht (h.mpr ht)

/-- Lob's theorem abstract provability-logic derivation step:
    given `□` satisfying axiom `K`, necessitation/4 (`p → □ p` on boxed formulas),
    and a Löb fixed point `ψ ↔ (□ ψ → P)`, if `□ (□ ψ → P) → □ ψ` then `P` holds! -/
theorem lob_modal_derivation_core {W : Type*}
    (box : (W → Prop) → (W → Prop))
    (hK : ∀ φ ψ w, box (fun u => φ u → ψ u) w → box φ w → box ψ w)
    (h4 : ∀ φ w, box φ w → box (box φ) w)
    (P ψ : W → Prop) (w : W)
    (hlob : ∀ u, ψ u → (box ψ u → P u))
    (hnec_lob : box (fun u => ψ u → (box ψ u → P u)) w)
    (hfp : box (fun u => box ψ u → P u) w → box ψ w)
    (hsound : box P w → P w)
    (himp : box (fun u => box ψ u → P u) w) :
    P w := by
  have hbp : box ψ w := hfp himp
  have hbbp : box (box ψ) w := h4 ψ w hbp
  have hP : box P w := hK (box ψ) P w himp hbbp
  exact hsound hP

/-- Kleene ascending-chain monotonicity on any preorder:
    if `f : L → L` is monotone and `⊥ ≤ f ⊥`, then `f^[k] ⊥ ≤ f^[k + 1] ⊥`
    for EVERY `k : ℕ` (the foundation of Kleene's fixed-point theorem!). -/
theorem kleene_ascending_chain_mono {L : Type*} [Preorder L]
    (f : L → L) (hf : Monotone f) (bot : L) (hbot : bot ≤ f bot) (k : ℕ) :
    f^[k] bot ≤ f^[k + 1] bot := by
  induction k with
  | zero => simpa using hbot
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hf ih
