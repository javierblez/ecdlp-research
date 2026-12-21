import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B29H_1

abbrev Tower6 (R : Type*) := R × R × R × R × R × R

def t6Mul {R : Type*} [CommRing R] (xi : R) (a b : Tower6 R) : Tower6 R :=
  let (a0, a1, a2, a3, a4, a5) := a
  let (b0, b1, b2, b3, b4, b5) := b
  (a0 * b0 + xi * (a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1),
   a0 * b1 + a1 * b0 + xi * (a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2),
   a0 * b2 + a1 * b1 + a2 * b0 + xi * (a3 * b5 + a4 * b4 + a5 * b3),
   a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + xi * (a4 * b5 + a5 * b4),
   a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 + xi * (a5 * b5),
   a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0)

def t6Conj {R : Type*} [CommRing R] (a : Tower6 R) : Tower6 R :=
  let (a0, a1, a2, a3, a4, a5) := a
  (a0, -a1, a2, -a3, a4, -a5)

/-- `p^2`-Frobenius on `F_{p^12} = F_{p^2}[w]/(w^6 - ξ)` via primitive 6th root `γ` (`γ^2 = γ - 1`, `γ^3 = -1`). -/
def t6Frob2 {R : Type*} [CommRing R] (γ : R) (a : Tower6 R) : Tower6 R :=
  let (a0, a1, a2, a3, a4, a5) := a
  (a0, γ * a1, (γ - 1) * a2, -a3, -γ * a4, -(γ - 1) * a5)

/-- `F_{p^12}` Order-6 `p^2`-Frobenius Ring Automorphism, `π_2^[3] = conj`, and Cyclotomic `G_{Φ_6}`
    Unitary Implication Theorem (`π(π g) * g = π g ⇒ g * π(π(π g)) = 1`). -/
theorem fp12_order6_frob_and_gphi6_unitary {R M : Type*} [CommRing R] [CommGroup M]
    (xi γ : R) (hγ : γ ^ 2 = γ - 1) (a b : Tower6 R)
    (π : M →* M) (g : M) (hcyc : π (π g) * g = π g) :
    (t6Frob2 γ (t6Mul xi a b) = t6Mul xi (t6Frob2 γ a) (t6Frob2 γ b)) ∧
    (t6Frob2 γ (t6Frob2 γ (t6Frob2 γ a)) = t6Conj a) ∧
    ((t6Frob2 γ)^[6] a = a) ∧
    (g * π (π (π g)) = 1) := by
  have hγ3 : γ ^ 3 = -1 := by
    calc γ ^ 3 = γ ^ 2 * γ := by ring
      _ = (γ - 1) * γ := by rw [hγ]
      _ = γ ^ 2 - γ := by ring
      _ = (γ - 1) - γ := by rw [hγ]
      _ = -1 := by ring
  have hcube : ∀ x : Tower6 R, t6Frob2 γ (t6Frob2 γ (t6Frob2 γ x)) = t6Conj x := by
    rintro ⟨x0, x1, x2, x3, x4, x5⟩
    unfold t6Frob2 t6Conj; dsimp only
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext (by ring) (Prod.ext ?_ ?_))))
    · ring_nf; simp only [hγ3]; ring
    · ring_nf; simp only [hγ, hγ3]; ring
    · ring_nf; simp only [hγ3]; ring
    · ring_nf; simp only [hγ, hγ3]; ring
  refine ⟨?_, hcube a, ?_, ?_⟩
  · rcases a with ⟨a0, a1, a2, a3, a4, a5⟩
    rcases b with ⟨b0, b1, b2, b3, b4, b5⟩
    unfold t6Frob2 t6Mul; dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
      (ring_nf; simp only [hγ]; ring)
  · change t6Frob2 γ (t6Frob2 γ (t6Frob2 γ (t6Frob2 γ (t6Frob2 γ (t6Frob2 γ a))))) = a
    rw [hcube, hcube]
    rcases a with ⟨a0, a1, a2, a3, a4, a5⟩
    unfold t6Conj; dsimp only
    refine Prod.ext rfl (Prod.ext (by ring) (Prod.ext rfl (Prod.ext (by ring) (Prod.ext rfl (by ring)))))
  · have hpi := congrArg π hcyc
    rw [map_mul] at hpi
    -- hpi : π (π (π g)) * π g = π (π g)
    have hmul : (g * π (π (π g))) * π g = 1 * π g := by
      calc (g * π (π (π g))) * π g = g * (π (π (π g)) * π g) := mul_assoc _ _ _
        _ = g * π (π g) := by rw [hpi]
        _ = π (π g) * g := mul_comm _ _
        _ = π g := hcyc
        _ = 1 * π g := (one_mul _).symm
    exact mul_right_cancel hmul

end B29H_1
