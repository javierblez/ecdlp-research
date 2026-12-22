import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B35C_2

def bitVal (b : Bool) : ℤ := if b then 1 else 0

def evalBits : ℤ → List Bool → ℤ
  | acc, [] => acc
  | acc, b :: bs => evalBits (2 * acc + bitVal b) bs

def shamirTab {G : Type*} [AddCommGroup G] (P Q : G) : Bool → Bool → G
  | false, false => 0
  | true,  false => P
  | false, true  => Q
  | true,  true  => P + Q

/-- Straus-Shamir simultaneous 2-scalar multiplication joint-binary double-and-add loop. -/
def shamirFold {G : Type*} [AddCommGroup G] (P Q : G) : G → List (Bool × Bool) → G
  | acc, [] => acc
  | acc, (ba, bb) :: bs => shamirFold P Q ((2 : ℤ) • acc + shamirTab P Q ba bb) bs

private lemma shamirTab_eq {G : Type*} [AddCommGroup G] (P Q : G) (ba bb : Bool) :
    shamirTab P Q ba bb = bitVal ba • P + bitVal bb • Q := by
  cases ba <;> cases bb <;> simp [shamirTab, bitVal]

/-- Straus-Shamir Simultaneous Multi-Scalar Multiplication (`a • P + b • Q`) Joint-Binary Loop
    Invariant & Exactness Theorem over ANY `AddCommGroup G`. -/
theorem straus_shamir_joint_msm_exact {G : Type*} [AddCommGroup G] (P Q : G) :
    (∀ (bs : List (Bool × Bool)) (u v : ℤ),
      shamirFold P Q (u • P + v • Q) bs =
      evalBits u (bs.map Prod.fst) • P + evalBits v (bs.map Prod.snd) • Q) ∧
    (∀ (bs : List (Bool × Bool)),
      shamirFold P Q 0 bs =
      evalBits 0 (bs.map Prod.fst) • P + evalBits 0 (bs.map Prod.snd) • Q) := by
  have hinv : ∀ (bs : List (Bool × Bool)) (u v : ℤ),
      shamirFold P Q (u • P + v • Q) bs =
      evalBits u (bs.map Prod.fst) • P + evalBits v (bs.map Prod.snd) • Q := by
    intro bs
    induction bs with
    | nil => intro u v; rfl
    | cons h t ih =>
      rcases h with ⟨ba, bb⟩
      intro u v
      unfold shamirFold
      simp only [List.map_cons, evalBits]
      have hstep : (2 : ℤ) • (u • P + v • Q) + shamirTab P Q ba bb =
          (2 * u + bitVal ba) • P + (2 * v + bitVal bb) • Q := by
        rw [zsmul_add, ← mul_zsmul, ← mul_zsmul, shamirTab_eq, add_zsmul, add_zsmul]
        abel
      rw [hstep, ih (2 * u + bitVal ba) (2 * v + bitVal bb)]
  refine ⟨hinv, fun bs => ?_⟩
  have h0 : (0 : G) = (0 : ℤ) • P + (0 : ℤ) • Q := by simp
  rw [h0, hinv bs 0 0]

end B35C_2
