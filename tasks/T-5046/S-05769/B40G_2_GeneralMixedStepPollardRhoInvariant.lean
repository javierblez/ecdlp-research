import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B40G_2

def rhoStep {G : Type*} [AddCommGroup G] {m : ℕ}
    (G0 Q : G) (part : G → Fin m) (isDbl : Fin m → Bool) (u v : Fin m → ℤ)
    (st : G × ℤ × ℤ) : G × ℤ × ℤ :=
  let (R, α, β) := st
  let k := part R
  if isDbl k then (R + R, 2 * α, 2 * β)
  else (R + (u k • G0 + v k • Q), α + u k, β + v k)

def rhoIter {G : Type*} [AddCommGroup G] {m : ℕ}
    (G0 Q : G) (part : G → Fin m) (isDbl : Fin m → Bool) (u v : Fin m → ℤ) :
    ℕ → G × ℤ × ℤ → G × ℤ × ℤ
  | 0, st => st
  | n + 1, st => rhoStep G0 Q part isDbl u v (rhoIter G0 Q part isDbl u v n st)

/-- General `m`-Partition Mixed Adding/Doubling Pollard-Rho Affine-Combination Loop Invariant &
    Collision Relation Theorem over ANY `AddCommGroup G`. -/
theorem general_mixed_step_pollard_rho_invariant {G : Type*} [AddCommGroup G] {m : ℕ}
    (G0 Q : G) (part : G → Fin m) (isDbl : Fin m → Bool) (u v : Fin m → ℤ) :
    (∀ (R : G) (α β : ℤ), R = α • G0 + β • Q →
      let st' := rhoStep G0 Q part isDbl u v (R, α, β)
      st'.1 = st'.2.1 • G0 + st'.2.2 • Q) ∧
    (∀ (n : ℕ) (α0 β0 : ℤ),
      let st := rhoIter G0 Q part isDbl u v n (α0 • G0 + β0 • Q, α0, β0)
      st.1 = st.2.1 • G0 + st.2.2 • Q) ∧
    (∀ (n1 n2 : ℕ) (α1 β1 α2 β2 : ℤ),
      let s1 := rhoIter G0 Q part isDbl u v n1 (α1 • G0 + β1 • Q, α1, β1)
      let s2 := rhoIter G0 Q part isDbl u v n2 (α2 • G0 + β2 • Q, α2, β2)
      s1.1 = s2.1 → (s1.2.2 - s2.2.2) • Q = (s2.2.1 - s1.2.1) • G0) := by
  have hstep : ∀ (R : G) (α β : ℤ), R = α • G0 + β • Q →
      let st' := rhoStep G0 Q part isDbl u v (R, α, β)
      st'.1 = st'.2.1 • G0 + st'.2.2 • Q := by
    intro R α β hR
    unfold rhoStep; dsimp only
    split_ifs
    · dsimp only
      rw [hR, two_mul, two_mul, add_zsmul, add_zsmul]; abel
    · dsimp only
      rw [hR, add_zsmul, add_zsmul]; abel
  have hiter : ∀ (n : ℕ) (α0 β0 : ℤ),
      let st := rhoIter G0 Q part isDbl u v n (α0 • G0 + β0 • Q, α0, β0)
      st.1 = st.2.1 • G0 + st.2.2 • Q := by
    intro n α0 β0
    induction n with
    | zero => rfl
    | succ k ih =>
      unfold rhoIter
      exact hstep _ _ _ ih
  refine ⟨hstep, hiter, ?_⟩
  intro n1 n2 α1 β1 α2 β2
  dsimp only
  intro hcol
  have h1 := hiter n1 α1 β1
  have h2 := hiter n2 α2 β2
  dsimp only at h1 h2
  rw [h1, h2] at hcol
  have h0 : (rhoIter G0 Q part isDbl u v n1 (α1 • G0 + β1 • Q, α1, β1)).2.1 • G0 +
      (rhoIter G0 Q part isDbl u v n1 (α1 • G0 + β1 • Q, α1, β1)).2.2 • Q -
      ((rhoIter G0 Q part isDbl u v n2 (α2 • G0 + β2 • Q, α2, β2)).2.1 • G0 +
      (rhoIter G0 Q part isDbl u v n2 (α2 • G0 + β2 • Q, α2, β2)).2.2 • Q) = 0 := by
    rw [hcol, sub_self]
  rw [sub_zsmul, sub_zsmul]
  calc (rhoIter G0 Q part isDbl u v n1 (α1 • G0 + β1 • Q, α1, β1)).2.2 • Q +
        -((rhoIter G0 Q part isDbl u v n2 (α2 • G0 + β2 • Q, α2, β2)).2.2 • Q)
      = ((rhoIter G0 Q part isDbl u v n1 (α1 • G0 + β1 • Q, α1, β1)).2.1 • G0 +
         (rhoIter G0 Q part isDbl u v n1 (α1 • G0 + β1 • Q, α1, β1)).2.2 • Q -
         ((rhoIter G0 Q part isDbl u v n2 (α2 • G0 + β2 • Q, α2, β2)).2.1 • G0 +
          (rhoIter G0 Q part isDbl u v n2 (α2 • G0 + β2 • Q, α2, β2)).2.2 • Q)) +
        ((rhoIter G0 Q part isDbl u v n2 (α2 • G0 + β2 • Q, α2, β2)).2.1 • G0 +
         -((rhoIter G0 Q part isDbl u v n1 (α1 • G0 + β1 • Q, α1, β1)).2.1 • G0)) := by abel
    _ = 0 + _ := by rw [h0]
    _ = _ := zero_add _

end B40G_2
