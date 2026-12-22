import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B33F_1

def eAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
def eSub (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 - y.1, x.2 - y.2)
def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eConj (x : ℤ × ℤ) : ℤ × ℤ := (x.1 - x.2, -x.2)
def eNorm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2
def eDvd (a b : ℤ × ℤ) : Prop := ∃ q : ℤ × ℤ, b = eMul a q

def eQuo (α β : ℤ × ℤ) : ℤ × ℤ :=
  let N := eNorm β
  let p := eMul α (eConj β)
  ((2 * p.1 + N) / (2 * N), (2 * p.2 + N) / (2 * N))

def eRem (α β : ℤ × ℤ) : ℤ × ℤ :=
  eSub α (eMul β (eQuo α β))

private lemma eNorm_nonneg (x : ℤ × ℤ) : 0 ≤ eNorm x := by
  rcases x with ⟨a, b⟩; unfold eNorm; dsimp only
  have h4 : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
  nlinarith

private lemma eNorm_eq_zero_iff (x : ℤ × ℤ) : eNorm x = 0 ↔ x = (0, 0) := by
  rcases x with ⟨a, b⟩; unfold eNorm; dsimp only
  constructor
  · intro h
    have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    have ha : a = 0 := by nlinarith
    exact Prod.ext ha hb
  · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring

private lemma eNorm_rem_lt (α β : ℤ × ℤ) (hβ : 0 < eNorm β) :
    eNorm (eRem α β) < eNorm β := by
  set N := eNorm β
  set p := eMul α (eConj β)
  set q1 := (2 * p.1 + N) / (2 * N)
  set q2 := (2 * p.2 + N) / (2 * N)
  have hdiv1 := Int.mul_ediv_add_emod (2 * p.1 + N) (2 * N)
  have hlt1 := Int.emod_lt_of_pos (2 * p.1 + N) (by omega : 0 < 2 * N)
  have hge1 := Int.emod_nonneg (2 * p.1 + N) (by omega : 2 * N ≠ 0)
  have hdiv2 := Int.mul_ediv_add_emod (2 * p.2 + N) (2 * N)
  have hlt2 := Int.emod_lt_of_pos (2 * p.2 + N) (by omega : 0 < 2 * N)
  have hge2 := Int.emod_nonneg (2 * p.2 + N) (by omega : 2 * N ≠ 0)
  have hq1_lo : -N ≤ 2 * (p.1 - q1 * N) := by dsimp only [q1]; linarith
  have hq1_hi : 2 * (p.1 - q1 * N) ≤ N := by dsimp only [q1]; linarith
  have hq2_lo : -N ≤ 2 * (p.2 - q2 * N) := by dsimp only [q2]; linarith
  have hq2_hi : 2 * (p.2 - q2 * N) ≤ N := by dsimp only [q2]; linarith
  set r := eRem α β
  have h1 : eMul r (eConj β) = (p.1 - q1 * N, p.2 - q2 * N) := by
    rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩
    dsimp only [r, eRem, eQuo, N, p, q1, q2, eSub, eMul, eConj, eNorm]
    apply Prod.ext <;> ring
  have hnm : eNorm (eMul r (eConj β)) = eNorm r * eNorm (eConj β) := by
    rcases r with ⟨r1, r2⟩; rcases β with ⟨c, d⟩; unfold eNorm eMul eConj; dsimp only; ring
  have hnc : eNorm (eConj β) = N := by
    rcases β with ⟨c, d⟩; dsimp only [N]; unfold eNorm eConj; dsimp only; ring
  have hnr_eq : eNorm r * N = eNorm (p.1 - q1 * N, p.2 - q2 * N) := by
    calc eNorm r * N = eNorm r * eNorm (eConj β) := by rw [hnc]
      _ = eNorm (eMul r (eConj β)) := hnm.symm
      _ = eNorm (p.1 - q1 * N, p.2 - q2 * N) := by rw [h1]
  set u1 := 2 * (p.1 - q1 * N)
  set u2 := 2 * (p.2 - q2 * N)
  have h4n : 4 * eNorm r * N = u1 ^ 2 - u1 * u2 + u2 ^ 2 := by
    calc 4 * eNorm r * N = 4 * (eNorm r * N) := by ring
      _ = 4 * eNorm (p.1 - q1 * N, p.2 - q2 * N) := by rw [hnr_eq]
      _ = u1 ^ 2 - u1 * u2 + u2 ^ 2 := by unfold eNorm; dsimp only [u1, u2]; ring
  have hhex : u1 ^ 2 - u1 * u2 + u2 ^ 2 ≤ 3 * N ^ 2 := by nlinarith
  have h4le : 4 * eNorm r ≤ 3 * N := by nlinarith
  omega

/-- Computable terminating Extended Euclidean Algorithm `eExtGcd α β = (g, u, v)` in `ℤ[ω]`. -/
def eExtGcd (α β : ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  if _h : eNorm β = 0 then
    (α, (1, 0), (0, 0))
  else
    let q := eQuo α β
    let r := eRem α β
    let (g, u', v') := eExtGcd β r
    (g, v', eSub u' (eMul v' q))
termination_by (eNorm β).toNat
decreasing_by
  have hpos : 0 < eNorm β := by have := eNorm_nonneg β; omega
  have hlt := eNorm_rem_lt α β hpos
  have _hnn := eNorm_nonneg (eRem α β)
  omega

/-- Verified Extended Euclidean Algorithm & Bezout-GCD Principal-Ideal Theorem in `ℤ[ω]`. -/
theorem eisenstein_verified_extgcd_and_bezout (α β : ℤ × ℤ) :
    let (g, u, v) := eExtGcd α β
    (eAdd (eMul u α) (eMul v β) = g) ∧
    (eDvd g α ∧ eDvd g β) ∧
    (∀ d : ℤ × ℤ, eDvd d α → eDvd d β → eDvd d g) := by
  have hmain : ∀ (k : ℕ) (a b : ℤ × ℤ), (eNorm b).toNat = k →
      let (g, u, v) := eExtGcd a b
      (eAdd (eMul u a) (eMul v b) = g) ∧
      (eDvd g a ∧ eDvd g b) ∧
      (∀ d : ℤ × ℤ, eDvd d a → eDvd d b → eDvd d g) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a b hk
      by_cases hb0 : eNorm b = 0
      · rw [eExtGcd]; simp only [hb0, ↓reduceDIte]
        have hb : b = (0, 0) := (eNorm_eq_zero_iff b).mp hb0
        subst hb
        refine ⟨?_, ⟨⟨(1, 0), ?_⟩, ⟨(0, 0), ?_⟩⟩, fun d hda _ => hda⟩
        · rcases a with ⟨a1, a2⟩; unfold eAdd eMul; dsimp only; apply Prod.ext <;> ring
        · rcases a with ⟨a1, a2⟩; unfold eMul; dsimp only; apply Prod.ext <;> ring
        · rcases a with ⟨a1, a2⟩; unfold eMul; dsimp only; apply Prod.ext <;> ring
      · have hpos : 0 < eNorm b := by have := eNorm_nonneg b; omega
        have hlt := eNorm_rem_lt a b hpos
        have hnn := eNorm_nonneg (eRem a b)
        have hrec := ih (eNorm (eRem a b)).toNat (by omega) b (eRem a b) rfl
        rw [eExtGcd]; simp only [hb0, ↓reduceDIte]
        set q := eQuo a b
        set r := eRem a b
        rcases hrec with ⟨hbez, ⟨⟨qb, hqb⟩, ⟨qr, hqr⟩⟩, huniv⟩
        set g := (eExtGcd b r).1
        set u' := (eExtGcd b r).2.1
        set v' := (eExtGcd b r).2.2
        have ha_eq : a = eAdd (eMul b q) r := by
          have hr_def : r = eSub a (eMul b q) := rfl
          rw [hr_def]
          rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases q with ⟨q1, q2⟩
          unfold eAdd eSub eMul; dsimp only; apply Prod.ext <;> ring
        refine ⟨?_, ⟨?_, ⟨qb, hqb⟩⟩, ?_⟩
        · calc eAdd (eMul v' a) (eMul (eSub u' (eMul v' q)) b)
              = eAdd (eMul u' b) (eMul v' (eSub a (eMul b q))) := by
                  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases q with ⟨q1, q2⟩
                  rcases u' with ⟨u1, u2⟩; rcases v' with ⟨v1, v2⟩
                  unfold eAdd eSub eMul; dsimp only; apply Prod.ext <;> ring
            _ = eAdd (eMul u' b) (eMul v' r) := rfl
            _ = g := hbez
        · refine ⟨eAdd (eMul qb q) qr, ?_⟩
          rw [ha_eq, hqb, hqr]
          rcases g with ⟨g1, g2⟩; rcases qb with ⟨x1, x2⟩; rcases q with ⟨q1, q2⟩; rcases qr with ⟨y1, y2⟩
          unfold eAdd eMul; dsimp only; apply Prod.ext <;> ring
        · intro d ⟨da, hda⟩ ⟨db, hdb⟩
          apply huniv d ⟨db, hdb⟩
          refine ⟨eSub da (eMul db q), ?_⟩
          have hr_def : r = eSub a (eMul b q) := rfl
          rw [hr_def, hda, hdb]
          rcases d with ⟨d1, d2⟩; rcases da with ⟨x1, x2⟩; rcases db with ⟨y1, y2⟩; rcases q with ⟨q1, q2⟩
          unfold eSub eMul; dsimp only; apply Prod.ext <;> ring
  exact hmain (eNorm β).toNat α β rfl

end B33F_1
