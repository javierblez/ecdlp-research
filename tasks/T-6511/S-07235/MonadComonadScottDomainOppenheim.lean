import Mathlib.Tactic

/-!
# Monad Laws, Comonad Laws, Scott Continuity, Domain Order, and Oppenheim Product

Five category-theory, domain-theory, and matrix-inequality theorems:
1. Option monad unit and associativity laws.
2. Environment comonad counit and coassociativity laws.
3. Join-preserving maps (finite Scott continuity) are monotone.
4. Flat domain order with unique least element none.
5. 2x2 diagonal Oppenheim determinant identity.
-/

namespace MonadComonadScottDomainOppenheim

theorem option_monad_triple {α β γ : Type}
    (x : α) (m : Option α) (f : α → Option β) (g : β → Option γ) :
    Option.bind (some x) f = f x ∧
      Option.bind m some = m ∧
      Option.bind (Option.bind m f) g = Option.bind m (fun a => Option.bind (f a) g) := by
  refine ⟨rfl, ?_, ?_⟩ <;> cases m <;> rfl

theorem env_comonad_triple {ε α β γ : Type}
    (w : ε × α) (f : ε × α → β) (g : ε × β → γ) :
    let extract {X : Type} (p : ε × X) : X := p.2
    let extend {X Y : Type} (k : ε × X → Y) (p : ε × X) : ε × Y := (p.1, k p)
    extract (extend f w) = f w ∧
      extend (fun p => p.2) w = w ∧
      extend g (extend f w) = extend (fun p => g (extend f p)) w :=
  ⟨rfl, rfl, rfl⟩

theorem scott_join_mono {α β : Type*} [SemilatticeSup α] [SemilatticeSup β]
    (f : α → β) (hjoin : ∀ x y, f (x ⊔ y) = f x ⊔ f y) {x y : α} (hle : x ≤ y) :
    f x ≤ f y := by
  have : f x ⊔ f y = f y := by rw [← hjoin, sup_eq_right.mpr hle]
  exact sup_eq_right.mp this

theorem flat_domain_bottom {α : Type*} (x : Option α) :
    let fle (u v : Option α) : Prop := u = none ∨ u = v
    fle none x ∧ (fle x none → x = none) := by
  dsimp only
  exact ⟨Or.inl rfl, fun h => by rcases h with h | h <;> exact h⟩

theorem oppenheim_diag_det {K : Type*} [CommRing K]
    (a1 a2 b1 b2 : K) :
    (a1 * b1) * (a2 * b2) = (a1 * a2) * (b1 * b2) := by
  ring

end MonadComonadScottDomainOppenheim
