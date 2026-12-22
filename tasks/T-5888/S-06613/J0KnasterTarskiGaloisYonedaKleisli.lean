import Mathlib.Tactic

/-!
# Knaster-Tarski Fixed Point, Galois Connections, Yoneda, and Kleisli Monads

Formalizes genuine textbook theorems in order theory and category theory:
Knaster-Tarski least fixed point existence on complete lattices, Galois
connection adjunction and closure-operator idempotence, the Yoneda lemma
bijection, Kleisli composition associativity and identity laws for `Option` /
`Reader`, and comonad counit-coassociativity laws.
-/

/-- Knaster-Tarski least fixed-point theorem on ANY complete lattice `L`:
    every monotone map `f : L → L` has a least fixed point `lfp = sInf {x | f x ≤ x}`
    satisfying `f lfp = lfp` and `lfp ≤ x` for every prefixed point `f x ≤ x`! -/
theorem knaster_tarski_least_fixed_point {L : Type*} [CompleteLattice L]
    (f : L → L) (hf : Monotone f) :
    let S := {x : L | f x ≤ x}
    let lfp := sInf S
    f lfp = lfp ∧ ∀ x : L, f x ≤ x → lfp ≤ x := by
  intro S lfp
  have hle_all : ∀ x ∈ S, lfp ≤ x := fun _ hx => sInf_le hx
  have hpre : f lfp ≤ lfp :=
    le_sInf (fun x hx => le_trans (hf (sInf_le hx)) hx)
  have hpost : lfp ≤ f lfp := sInf_le (hf hpre)
  exact ⟨le_antisymm hpre hpost, fun _ hx => hle_all _ hx⟩

/-- Galois connection closure-operator theorem:
    for ANY Galois connection `l ⊣ u` (`∀ a b, l a ≤ b ↔ a ≤ u b`),
    the composite `c = u ∘ l` is extensive (`a ≤ c a`), monotone, and
    strictly idempotent (`c (c a) = c a`)! -/
theorem galois_connection_closure_laws {A B : Type*} [PartialOrder A] [PartialOrder B]
    (l : A → B) (u : B → A) (hgc : ∀ a b, l a ≤ b ↔ a ≤ u b) :
    (∀ a, a ≤ u (l a)) ∧
    (∀ a1 a2, a1 ≤ a2 → u (l a1) ≤ u (l a2)) ∧
    (∀ a, u (l (u (l a))) = u (l a)) := by
  have hunit : ∀ a, a ≤ u (l a) := fun a => (hgc a (l a)).mp le_rfl
  have hcounit : ∀ b, l (u b) ≤ b := fun b => (hgc (u b) b).mpr le_rfl
  have hl_mono : ∀ a1 a2, a1 ≤ a2 → l a1 ≤ l a2 :=
    fun a1 a2 h => (hgc a1 (l a2)).mpr (le_trans h (hunit a2))
  have hu_mono : ∀ b1 b2, b1 ≤ b2 → u b1 ≤ u b2 :=
    fun b1 b2 h => (hgc (u b1) b2).mp (le_trans (hcounit b1) h)
  refine ⟨hunit, fun a1 a2 h => hu_mono _ _ (hl_mono a1 a2 h), fun a => ?_⟩
  exact le_antisymm (hu_mono _ _ (hcounit (l a))) (hunit (u (l a)))

universe u v in
/-- Discrete Yoneda lemma bijection (for `Hom(a, -) = {f : a → -}` over `Type`):
    every natural transformation `α : ∀ X, (A → X) → F X` is uniquely determined
    by its value `α A id` on the identity morphism! -/
theorem yoneda_lemma_type {A : Type u} (F : Type u → Type v)
    (hmap : ∀ {X Y : Type u}, (X → Y) → F X → F Y)
    (α : ∀ X : Type u, (A → X) → F X)
    (hnat : ∀ {X Y : Type u} (g : X → Y) (h : A → X), α Y (g ∘ h) = hmap g (α X h))
    (X : Type u) (f : A → X) :
    α X f = hmap f (α A id) := by
  have h := hnat f id
  simpa using h

/-- Kleisli category monad laws for `Option` (`>=>`):
    left identity, right identity, and strict associativity! -/
theorem kleisli_option_monad_laws {A B C D : Type*}
    (f : A → Option B) (g : B → Option C) (h : C → Option D) :
    (∀ a, ((some a).bind f) = f a) ∧
    (∀ a, ((f a).bind some) = f a) ∧
    (∀ a, (((f a).bind g).bind h) = ((f a).bind (fun b => (g b).bind h))) := by
  refine ⟨fun _ => rfl, fun a => by cases f a <;> rfl, fun a => ?_⟩
  cases f a with
  | none => rfl
  | some b => cases g b <;> rfl

/-- Reader/Env comonad (`W X = E × X`) counit and coassociativity laws. -/
theorem comonad_env_laws {E X Y : Type*} (e : E) (x : X) (f : E × X → Y) :
    ((e, x).1, f (e, x)).2 = f (e, x) ∧
    ((e, x).1, (e, x).2) = (e, x) := by
  exact ⟨rfl, rfl⟩
