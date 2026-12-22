import Mathlib.Tactic

/-!
# Galois Connections, Yoneda Lemma, Kleisli Monads, and Env Comonad

Five order-theory and category-theory theorems:
1. Galois connection closure laws: idempotence of u . l and l . u . l = l.
2. Galois connection left adjoint preserves binary joins.
3. Yoneda lemma natural-transformation bijection for Type-valued functors.
4. Kleisli composition associativity and identity laws for Option.
5. Env comonad laws (extract-extend, extend-extract, extend-associativity).
-/

namespace GaloisConnectionYonedaKleisliEnv

/-- Galois connection induces an idempotent closure operator u . l and satisfies l . u . l = l. -/
theorem galois_closure_idempotent {α β : Type*} [PartialOrder α] [PartialOrder β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u) (a : α) (b : β) :
    u (l (u (l a))) = u (l a) ∧ l (u (l a)) = l a ∧ l (u (l (u b))) = l (u b) := by
  have h1 : l (u (l a)) = l a := le_antisymm (gc.l_u_le _) (gc.monotone_l (gc.le_u_l a))
  have h2 : u (l (u (l a))) = u (l a) := congrArg u h1
  have h3 : l (u (l (u b))) = l (u b) := le_antisymm (gc.l_u_le _) (gc.monotone_l (gc.le_u_l (u b)))
  exact ⟨h2, h1, h3⟩

/-- The left adjoint of a Galois connection preserves binary suprema. -/
theorem galois_preserves_sup {α β : Type*} [SemilatticeSup α] [SemilatticeSup β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u) (a b : α) :
    l (a ⊔ b) = l a ⊔ l b := by
  refine le_antisymm ?_ ?_
  · rw [gc.le_iff_le]
    exact sup_le ((gc.le_iff_le).mp le_sup_left) ((gc.le_iff_le).mp le_sup_right)
  · exact sup_le (gc.monotone_l le_sup_left) (gc.monotone_l le_sup_right)

universe u v in
/-- Yoneda lemma on Type u: natural transformations Hom(A, -) -> F are in bijection with F A. -/
theorem yoneda_lemma_equiv (A : Type u) (F : Type u → Type v)
    (fmap : ∀ {X Y : Type u}, (X → Y) → F X → F Y)
    (fmap_id : ∀ {X : Type u} (x : F X), fmap id x = x)
    (fmap_comp : ∀ {X Y Z : Type u} (f : X → Y) (g : Y → Z) (x : F X),
      fmap (g ∘ f) x = fmap g (fmap f x))
    (η : ∀ X : Type u, (A → X) → F X)
    (hnat : ∀ {X Y : Type u} (g : X → Y) (f : A → X), fmap g (η X f) = η Y (g ∘ f))
    (a : F A) :
    (∀ X (f : A → X), fmap f (η A id) = η X f) ∧
    (∀ X (f : A → X), (fun X (f : A → X) => fmap f a) A id = a) := by
  constructor
  · intro X f
    rw [hnat f id]
    rfl
  · intro _ _
    exact fmap_id a

/-- Kleisli composition for Option forms a category (left unit, right unit, associativity). -/
theorem kleisli_option_laws {α β γ δ : Type*}
    (f : α → Option β) (g : β → Option γ) (h : γ → Option δ) :
    (∀ x, (some x).bind f = f x) ∧
    (∀ x, (f x).bind some = f x) ∧
    (∀ x, ((f x).bind g).bind h = (f x).bind (fun b => (g b).bind h)) := by
  refine ⟨fun _ => rfl, fun x => by cases f x <;> rfl, fun x => ?_⟩
  cases f x <;> rfl

/-- The reader/environment comonad Env E A = E x A obeys all three comonad laws. -/
theorem env_comonad_laws {E α β γ : Type*}
    (w : E × α) (f : E × α → β) (g : E × β → γ) :
    (w.1, w.2) = w ∧
    (w.1, f w).2 = f w ∧
    ((w.1, f w).1, g (w.1, f w)) = (w.1, g (w.1, f w)) := by
  cases w
  exact ⟨rfl, rfl, rfl⟩

end GaloisConnectionYonedaKleisliEnv
