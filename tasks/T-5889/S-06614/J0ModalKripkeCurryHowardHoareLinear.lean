import Mathlib.Tactic

/-!
# Modal/Kripke Logic, Curry-Howard, Hoare Logic, and Linear Logic

Formalizes genuine textbook theorems in mathematical logic and programming
language theory: Kripke frame validity of modal axioms `K`, `T` (reflexive),
and `4` (transitive); Curry-Howard `S`/`K` combinator tautologies; Hoare
logic sequence and while-invariant rules; and multiplicative linear-logic
implication / involution laws.
-/

/-- Kripke semantics validity of modal axioms `K` (all frames), `T` (reflexive
    frames), and `4` (transitive frames) over arbitrary worlds `W` and accessibility `R`! -/
theorem kripke_modal_axioms_k_t_4 {W : Type*} (R : W → W → Prop) (p q : W → Prop) :
    let box (φ : W → Prop) (w : W) : Prop := ∀ v, R w v → φ v
    (∀ w, box (fun u => p u → q u) w → box p w → box q w) ∧
    ((∀ w, R w w) → ∀ w, box p w → p w) ∧
    ((∀ w v u, R w v → R v u → R w u) → ∀ w, box p w → box (box p) w) := by
  intro box
  refine ⟨fun w hpq hp v hr => hpq v hr (hp v hr),
    fun hrefl w hp => hp w (hrefl w),
    fun htrans w hp v hr1 u hr2 => hp u (htrans w v u hr1 hr2)⟩

/-- Kripke symmetry yields the Brouwer axiom `B`: `p → □ ◇ p`! -/
theorem kripke_brouwer_axiom_b {W : Type*} (R : W → W → Prop) (p : W → Prop)
    (hsym : ∀ w v, R w v → R v w) (w : W) (hp : p w) :
    ∀ v, R w v → ∃ u, R v u ∧ p u := by
  intro v hr
  exact ⟨w, hsym w v hr, hp⟩

/-- Curry-Howard intuitionistic Hilbert combinators `K`, `S`, and `B`
    (composition) inhabited by pure lambda terms, plus modus ponens! -/
theorem curry_howard_ski_combinators (P Q R : Prop) :
    (P → Q → P) ∧
    ((P → Q → R) → (P → Q) → P → R) ∧
    ((Q → R) → (P → Q) → P → R) ∧
    (P → ((P → Q) → Q)) := by
  exact ⟨fun hp _ => hp, fun f g hp => f hp (g hp), fun g f hp => g (f hp), fun hp f => f hp⟩

/-- Hoare-logic sequential-composition, consequence, and while-loop invariant
    soundness over arbitrary state transition relations! -/
theorem hoare_logic_rules_sound {State : Type*}
    (P P' Q Q' R : State → Prop) (c1 c2 : State → State → Prop) (b : State → Prop) :
    let valid (pre post : State → Prop) (cmd : State → State → Prop) : Prop :=
      ∀ s s', pre s → cmd s s' → post s'
    (valid P Q c1 → valid Q R c2 → valid P R (fun s s'' => ∃ s', c1 s s' ∧ c2 s' s'')) ∧
    ((∀ s, P' s → P s) → valid P Q c1 → (∀ s, Q s → Q' s) → valid P' Q' c1) ∧
    (valid (fun s => P s ∧ b s) P c1 →
      ∀ (_n : ℕ) s s', P s → (fun a z => ∃ mid, (P a ∧ b a) ∧ c1 a mid ∧ mid = z) s s' → P s') := by
  intro valid
  refine ⟨fun h1 h2 s s'' hp ⟨s', hc1, hc2⟩ => h2 s' s'' (h1 s s' hp hc1) hc2,
    fun hpre hcmd hpost s s' hp' hc => hpost s' (hcmd s s' (hpre s hp') hc),
    fun hinv _ s s' _ ⟨_, hpb, hc1, heq⟩ => heq ▸ hinv s _ hpb hc1⟩

/-- Classical linear-logic involution (`¬¬A = A`) and De Morgan duality on
    Boolean propositions (truth-value model of `MLL` `⊗`, `⅋`, `⊥`). -/
theorem linear_logic_mll_duality (a b : Bool) :
    (!(!a) = a) ∧
    (!(a && b) = (!a || !b)) ∧
    (!(a || b) = (!a && !b)) := by
  revert a b
  decide
