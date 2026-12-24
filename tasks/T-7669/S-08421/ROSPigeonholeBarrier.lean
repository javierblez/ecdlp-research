import Mathlib

namespace ROSPigeonholeBarrier

theorem no_surjective_binary_map_of_two_pow_lt {ell r : ℕ} (h : 2 ^ ell < r)
    (f : (Fin ell → Bool) → Fin r) : ¬ Function.Surjective f := by
  intro hf
  have hcard := Fintype.card_le_of_surjective f hf
  have hdom : Fintype.card (Fin ell → Bool) = 2 ^ ell := by
    simp
  have hcod : Fintype.card (Fin r) = r := by simp
  rw [hdom, hcod] at hcard
  omega

theorem exists_unreachable_residue {ell r : ℕ} (h : 2 ^ ell < r)
    (f : (Fin ell → Bool) → Fin r) :
    ∃ y : Fin r, ∀ x : Fin ell → Bool, f x ≠ y := by
  by_contra hnone
  apply no_surjective_binary_map_of_two_pow_lt h f
  intro y
  by_contra hy
  exact hnone ⟨y, fun x hx => hy ⟨x, hx⟩⟩

end ROSPigeonholeBarrier
