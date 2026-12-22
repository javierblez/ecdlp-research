import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B34E_2

def evalLSB : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + 2 * evalLSB ds

def evalMSB : ℤ → List ℤ → ℤ
  | acc, [] => acc
  | acc, d :: ds => evalMSB (2 * acc + d) ds

/-- MSB-first Horner double-and-add loop with precomputed signed-digit table `T`. -/
def hornerFold {G : Type*} [AddCommGroup G] (T : ℤ → G) : G → List ℤ → G
  | acc, [] => acc
  | acc, d :: ds => hornerFold T ((2 : ℤ) • acc + T d) ds

private lemma evalMSB_append : ∀ (l1 l2 : List ℤ) (acc : ℤ),
    evalMSB acc (l1 ++ l2) = evalMSB (evalMSB acc l1) l2
  | [], _, _ => rfl
  | d :: ds, l2, acc => evalMSB_append ds l2 (2 * acc + d)

private lemma evalMSB_reverse : ∀ ds : List ℤ, evalMSB 0 ds.reverse = evalLSB ds := by
  intro ds
  induction ds with
  | nil => rfl
  | cons d t ih =>
    rw [List.reverse_cons, evalMSB_append, ih]
    simp only [evalMSB, evalLSB]; ring

/-- Precomputed-Table Signed-Window `w`-NAF MSB-First Horner Scalar-Multiplication Correctness
    Theorem over ANY `AddCommGroup G` and arbitrary signed-digit `List ℤ`. -/
theorem wnaf_horner_scalar_mult_correct {G : Type*} [AddCommGroup G]
    (P : G) (T : ℤ → G) (hT : ∀ d : ℤ, T d = d • P) :
    (∀ (ds : List ℤ) (acc : ℤ), hornerFold T (acc • P) ds = evalMSB acc ds • P) ∧
    (∀ ds : List ℤ, evalMSB 0 ds.reverse = evalLSB ds) ∧
    (∀ ds : List ℤ, hornerFold T 0 ds.reverse = evalLSB ds • P) := by
  have hinv : ∀ (ds : List ℤ) (acc : ℤ), hornerFold T (acc • P) ds = evalMSB acc ds • P := by
    intro ds
    induction ds with
    | nil => intro acc; rfl
    | cons d t ih =>
      intro acc
      unfold hornerFold evalMSB
      have hstep : (2 : ℤ) • (acc • P) + T d = (2 * acc + d) • P := by
        rw [hT d, ← mul_zsmul, ← add_zsmul]
      rw [hstep, ih (2 * acc + d)]
  refine ⟨hinv, evalMSB_reverse, ?_⟩
  intro ds
  have h0 : (0 : G) = (0 : ℤ) • P := (zero_zsmul P).symm
  rw [h0, hinv ds.reverse 0, evalMSB_reverse ds]

end B34E_2
