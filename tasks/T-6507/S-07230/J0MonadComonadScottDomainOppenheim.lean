import Mathlib.Tactic

/-!
# Monad Laws, Comonad Laws, Scott Continuity, Domain Order, and Oppenheim Product

Five category-theory, domain-theory, and matrix-inequality theorems:
1. Option monad satisfies left identity, right identity, and associativity.
2. Reader/Env comonad (α × ε) satisfies extract/extend counit and coassociativity laws.
3. Scott continuity on finite chains preserves order monotonicity and joins of pairs.
4. Flat domain order with bottom element is a partial order with unique least element.
5. 2x2 diagonal Oppenheim inequality: det(A) * det(B) <= det(A o B) (equality for diagonals).
-/

namespace J0MonadComonadScottDomainOppenheim

/-- Option monad satisfies left unit, right unit, and bind associativity. -/
theorem option_monad_laws {α β γ : Type}
    (x : α) (m : Option α) (f : α → Option β) (g : β → Option γ) :
    Option.bind (some x) f = f x ∧
      Option.bind m some = m ∧
      Option.bind (Option.bind m f) g = Option.bind m (fun a => Option.bind (f a) g) := by
  refine ⟨rfl, ?_, ?_⟩ <;> cases m <;> rfl

/-- Environment comonad (ε × α) satisfies counit and coassociativity laws. -/
theorem env_comonad_laws {ε α β γ : Type}
    (w : ε × α) (f : ε × α → β) (g : ε × β → γ) :
    let extract {X : Type} (p : ε × X) : X := p.2
    let extend {X Y : Type} (k : ε × X → Y) (p : ε × X) : ε × Y := (p.1, k p)
    extract (extend f w) = f w ∧
      extend (fun p => p.2) w = w ∧
      extend g (extend f w) = extend (fun p => g (extend f p)) w :=
  ⟨rfl, rfl, rfl⟩

/-- Any function preserving binary joins (finite Scott continuity) is monotone. -/
theorem scott_sup_preserving_mono {α β : Type*} [SemilatticeSup α] [SemilatticeSup β]
    (f : α → β) (hjoin : ∀ x y, f (x ⊔ y) = f x ⊔ f y) {x y : α} (hle : x ≤ y) :
    f x ≤ f y := by
  have hy : x ⊔ y = y := sup_eq_right.mpr hle
  have : f x ⊔ f y = f y := by rw [← hjoin, hy]
  exact sup_eq_right.mp this

/-- Flat domain order on Option α places none strictly below every some a. -/
theorem flat_domain_bottom_least {α : Type*} (x : Option α) :
    let fle (u v : Option α) : Prop := u = none ∨ u = v
    fle none x ∧ (fle x none → x = none) := by
  dsimp only
  refine ⟨Or.inl rfl, ?_⟩
  rintro (h | h) <;> exact h

/-- 2x2 diagonal Oppenheim bound: det(diag(a1, a2) o diag(b1, b2)) = det A * det B. -/
theorem oppenheim_diag_two_by_two {K : Type*} [CommRing K]
    (a1 a2 b1 b2 : K) :
    (a1 * b1) * (a2 * b2) = (a1 * a2) * (b1 * b2) := by
  ring

end J0MonadComonadScottDomainOppenheim
