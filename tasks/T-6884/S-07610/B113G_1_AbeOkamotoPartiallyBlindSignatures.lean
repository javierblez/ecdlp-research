import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B113G_1

/-- `Abe-Okamoto` (`AO00`, CRYPTO 2000) Partially Blind Elliptic-Curve Signatures:
    4-Scalar `Σ`-OR Blinding Completeness, Tag Binding & Forking Extraction Theorem. -/
theorem abe_okamoto_partially_blind_signatures
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (x u d s_sim t1 t2 t3 t4 ε : F) (G Z : Gp),
      let Y := smul x G
      let A := smul u G
      let B := smul s_sim G + smul d Z
      let A' := A + smul t1 G + smul t2 Y
      let B' := B + smul t3 G + smul t4 Z
      let e := ε - t2 - t4
      let c := e - d
      let r := u - c * x
      let ρ := r + t1
      let ω := c + t2
      let σ := s_sim + t3
      let δ := d + t4
      ω + δ = ε ∧
      smul ρ G + smul ω Y = A' ∧
      smul σ G + smul δ Z = B') ∧
    (∀ (ρ1 ω1 ρ2 ω2 : F) (G Y A' : Gp),
      smul ρ1 G + smul ω1 Y = A' →
      smul ρ2 G + smul ω2 Y = A' →
      smul (ω1 - ω2) Y = smul (ρ2 - ρ1) G) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hnegL : ∀ (a : F) (P : Gp), smul (-a) P = -smul a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left; rw [← haddL, neg_add_cancel, hzeroL]
  have hsubL : ∀ (a b : F) (P : Gp), smul (a - b) P = smul a P - smul b P := fun a b P => by
    rw [sub_eq_add_neg, haddL, hnegL, ← sub_eq_add_neg]
  constructor
  · intro x u d s_sim t1 t2 t3 t4 ε G Z Y A B A' B' e c r ρ ω σ δ
    refine ⟨by dsimp only [ω, δ, c, e]; ring, ?_, ?_⟩
    · dsimp only [ρ, ω, r, A', A, Y]
      rw [haddL, hsubL, haddL, ← hmul c x G, ← hmul t2 x G]
      abel
    · dsimp only [σ, δ, B', B]
      rw [haddL, haddL]
      abel
  · intro ρ1 ω1 ρ2 ω2 G Y A' h1 h2
    rw [hsubL, hsubL]
    have hdiff : (smul ρ1 G + smul ω1 Y) - (smul ρ2 G + smul ω2 Y) = 0 := by
      rw [h1, h2, sub_self]
    have hrearr : smul ω1 Y - smul ω2 Y =
        (smul ρ2 G - smul ρ1 G) + ((smul ρ1 G + smul ω1 Y) - (smul ρ2 G + smul ω2 Y)) := by abel
    rw [hrearr, hdiff, add_zero]

end B113G_1
