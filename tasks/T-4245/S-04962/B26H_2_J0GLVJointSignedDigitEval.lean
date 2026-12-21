import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel

namespace B26H_2

def evalDigitsAcc (acc : ℤ) : List ℤ → ℤ
  | [] => acc
  | d :: ds => evalDigitsAcc (2 * acc + d) ds

def evalDigits (ds : List ℤ) : ℤ := evalDigitsAcc 0 ds

/-- Simultaneous signed-digit / Solinas JSF double-and-add loop (MSB-first) for `k1•P + k2•Q`. -/
def evalJointLoop {G : Type*} [AddCommGroup G] (P Q : G) : G → List (ℤ × ℤ) → G
  | acc, [] => acc
  | acc, (d1, d2) :: ds => evalJointLoop P Q ((2 : ℤ) • acc + (d1 • P + d2 • Q)) ds

private lemma evalDigitsAcc_shift (a : ℤ) (ds : List ℤ) :
    evalDigitsAcc a ds = (2 : ℤ) ^ ds.length * a + evalDigitsAcc 0 ds := by
  induction ds generalizing a with
  | nil => simp [evalDigitsAcc]
  | cons d rest ih =>
    simp only [evalDigitsAcc, List.length_cons, pow_succ']
    rw [ih (2 * a + d), ih (2 * 0 + d)]
    have hmul : (2 : ℤ) ^ rest.length * (2 * a + d) =
        2 * (2 : ℤ) ^ rest.length * a + (2 : ℤ) ^ rest.length * (2 * 0 + d) := by
      calc (2 : ℤ) ^ rest.length * (2 * a + d)
          = (2 : ℤ) ^ rest.length * (2 * a) + (2 : ℤ) ^ rest.length * d := mul_add _ _ _
        _ = 2 * (2 : ℤ) ^ rest.length * a + (2 : ℤ) ^ rest.length * (2 * 0 + d) := by
              rw [mul_zero, zero_add, ← mul_assoc, mul_comm ((2 : ℤ) ^ rest.length) 2, mul_assoc]
    rw [hmul, add_assoc]

/-- Exact Simultaneous Signed-Digit / Solinas JSF `j = 0` GLV Scalar-Multiplication Loop Invariant
    & Correctness Theorem over ANY `AddCommGroup G` and arbitrary `ds : List (ℤ × ℤ)`. -/
theorem j0_glv_joint_signed_digit_eval {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (P : G) (lam : ℤ) (hφ : φ P = lam • P)
    (acc : G) (ds : List (ℤ × ℤ)) :
    (evalJointLoop P (φ P) acc ds =
      ((2 : ℤ) ^ ds.length) • acc +
      evalDigits (ds.map Prod.fst) • P +
      evalDigits (ds.map Prod.snd) • φ P) ∧
    (evalJointLoop P (φ P) 0 ds =
      (evalDigits (ds.map Prod.fst) + lam * evalDigits (ds.map Prod.snd)) • P) := by
  have hinv : ∀ (a : G) (L : List (ℤ × ℤ)),
      evalJointLoop P (φ P) a L =
        ((2 : ℤ) ^ L.length) • a +
        evalDigits (L.map Prod.fst) • P +
        evalDigits (L.map Prod.snd) • φ P := by
    intro a L
    induction L generalizing a with
    | nil =>
      simp [evalJointLoop, evalDigits, evalDigitsAcc]
    | cons hd tl ih =>
      rcases hd with ⟨d1, d2⟩
      simp only [evalJointLoop, List.map_cons, List.length_cons, evalDigits, evalDigitsAcc]
      rw [ih ((2 : ℤ) • a + (d1 • P + d2 • φ P))]
      rw [evalDigitsAcc_shift (2 * 0 + d1), evalDigitsAcc_shift (2 * 0 + d2)]
      simp only [List.length_map, mul_zero, zero_add, pow_succ']
      rw [zsmul_add, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
          add_zsmul, add_zsmul, mul_comm ((2 : ℤ) ^ tl.length) 2]
      abel
  refine ⟨hinv acc ds, ?_⟩
  rw [hinv 0 ds, zsmul_zero, zero_add, hφ, ← mul_zsmul, mul_comm _ lam, ← add_zsmul]

end B26H_2
