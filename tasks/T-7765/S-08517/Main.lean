import Mathlib

open scoped Classical
open scoped Function

namespace ECDLP.R983

/-- Lim–Lee small-subgroup confinement: for positive coprime `h,r`, the fiber
of the reduction map `ZMod (h*r) → ZMod h` over any residue `c : ZMod h` has
exact cardinality `r`. -/
theorem fiber_card_eq_r (h r : ℕ) [NeZero h] [NeZero r]
    (hcop : Nat.Coprime h r) (c : ZMod h) :
    Fintype.card
        {k : ZMod (h * r) //
          ZMod.castHom (dvd_mul_right h r) (ZMod h) k = c} = r := by
  let e := ZMod.chineseRemainder hcop
  have hfst : ∀ k : ZMod (h * r),
      (e k).1 = ZMod.castHom (dvd_mul_right h r) (ZMod h) k := by
    intro k
    simp [e, ZMod.chineseRemainder]
  let e1 : {k : ZMod (h * r) //
      ZMod.castHom (dvd_mul_right h r) (ZMod h) k = c} ≃
      {p : ZMod h × ZMod r // p.1 = c} :=
    { toFun := fun k =>
        ⟨e k.1, by
          have hk := hfst k.1
          change (e k.1).1 = c
          rw [hk]
          exact k.2⟩
      invFun := fun p =>
        ⟨e.symm p.1, by
          have hsymm : e (e.symm p.1) = p.1 := e.apply_symm_apply p.1
          have hk := hfst (e.symm p.1)
          change ZMod.castHom (dvd_mul_right h r) (ZMod h) (e.symm p.1) = c
          rw [← hk]
          show (e (e.symm p.1)).1 = c
          rw [hsymm]
          exact p.2⟩
      left_inv := fun k => by
        apply Subtype.ext
        exact e.symm_apply_apply k.1
      right_inv := fun p => by
        apply Subtype.ext
        exact e.apply_symm_apply p.1 }
  let e2 : {p : ZMod h × ZMod r // p.1 = c} ≃ ZMod r :=
    { toFun := fun p => p.1.2
      invFun := fun b => ⟨(c, b), rfl⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · exact p.2.symm
        · rfl
      right_inv := fun b => rfl }
  rw [Fintype.card_congr (e1.trans e2)]
  exact ZMod.card r

/-- Cofactor clearing projects into `r`-torsion. -/
theorem cofactor_clearing_projects {G : Type*} [AddCommGroup G] {h r : ℕ}
    (T : G) (hT : (h * r) • T = 0) : r • (h • T) = 0 := by
  rw [smul_smul, Nat.mul_comm]
  exact hT

/-- Small-order `h`-torsion is completely annihilated by cofactor clearing. -/
theorem small_torsion_annihilated {G : Type*} [AddCommGroup G] {h : ℕ}
    (T : G) (hT : h • T = 0) (k : ℕ) : k • (h • T) = 0 := by
  rw [hT, smul_zero]

/-- Smooth-order BSGS work upper bound: a list of at most `L` factors each at
most `B` has work sum `∑ (⌊√q⌋ + 1) ≤ L*(⌊√B⌋+1)`. -/
theorem bsgs_smooth_work_bound (qs : List ℕ) (B L : ℕ)
    (hlen : qs.length ≤ L) (hsmooth : ∀ q ∈ qs, q ≤ B) :
    (qs.map (fun q => Nat.sqrt q + 1)).sum ≤ L * (Nat.sqrt B + 1) := by
  have hsum : ∀ qs : List ℕ, (∀ q ∈ qs, q ≤ B) →
      (qs.map (fun q => Nat.sqrt q + 1)).sum ≤
        qs.length * (Nat.sqrt B + 1) := by
    intro qs
    induction qs with
    | nil =>
        intro _
        simp
    | cons q t ih =>
        intro hqmem
        have hq : q ≤ B := hqmem q (by simp)
        have hstep : Nat.sqrt q + 1 ≤ Nat.sqrt B + 1 :=
          Nat.add_le_add_right (Nat.sqrt_le_sqrt hq) 1
        have htail_mem : ∀ x ∈ t, x ≤ B := by
          intro x hx
          exact hqmem x (by simp [hx])
        have ih' := ih htail_mem
        calc
          ((q :: t).map (fun q => Nat.sqrt q + 1)).sum
              = (Nat.sqrt q + 1) + (t.map (fun q => Nat.sqrt q + 1)).sum := by
                simp
          _ ≤ (Nat.sqrt B + 1) + t.length * (Nat.sqrt B + 1) :=
                Nat.add_le_add hstep ih'
          _ = (t.length + 1) * (Nat.sqrt B + 1) := by
                rw [Nat.add_mul, one_mul, Nat.add_comm]
  have hmain := hsum qs hsmooth
  exact le_trans hmain (Nat.mul_le_mul_right (Nat.sqrt B + 1) hlen)

/-- Packaged ECDLP.R983.H3. -/
theorem H3 :
    (∀ (h r : ℕ) [NeZero h] [NeZero r], Nat.Coprime h r →
      ∀ c : ZMod h,
        Fintype.card
          {k : ZMod (h * r) //
            ZMod.castHom (dvd_mul_right h r) (ZMod h) k = c} = r) ∧
    (∀ {G : Type*} [AddCommGroup G] {h r : ℕ} (T : G),
      (h * r) • T = 0 → r • (h • T) = 0) ∧
    (∀ {G : Type*} [AddCommGroup G] {h : ℕ} (T : G),
      h • T = 0 → ∀ k : ℕ, k • (h • T) = 0) ∧
    (∀ (qs : List ℕ) (B L : ℕ), qs.length ≤ L →
      (∀ q ∈ qs, q ≤ B) →
      (qs.map (fun q => Nat.sqrt q + 1)).sum ≤ L * (Nat.sqrt B + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h r _ _ hcop c
    exact fiber_card_eq_r h r hcop c
  · intro G _ h r T hT
    exact cofactor_clearing_projects T hT
  · intro G _ h T hT k
    exact small_torsion_annihilated T hT k
  · intro qs B L hlen hsmooth
    exact bsgs_smooth_work_bound qs B L hlen hsmooth

end ECDLP.R983
