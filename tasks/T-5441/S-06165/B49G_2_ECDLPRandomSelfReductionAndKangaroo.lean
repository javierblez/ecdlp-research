import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B49G_2

def kangarooWalk {G : Type*} [AddCommGroup G] (G0 P : G) : List ℤ → G
  | [] => P
  | s :: rest => kangarooWalk G0 (P + s • G0) rest

private theorem kangarooWalk_eq {G : Type*} [AddCommGroup G] (G0 P : G) (steps : List ℤ) :
    kangarooWalk G0 P steps = P + steps.sum • G0 := by
  induction steps generalizing P with
  | nil => simp [kangarooWalk]
  | cons s rest ih =>
    simp only [kangarooWalk, List.sum_cons, ih, add_zsmul]
    abel

/-- ECDLP Worst-Case-to-Average-Case Random Self-Reduction & Pollard Kangaroo Tame/Wild Walk
    Collision Discrete-Log Extraction over ANY `AddCommGroup G`. -/
theorem ecdlp_random_self_reduction_and_kangaroo
    {G : Type*} [AddCommGroup G] (G0 : G) (n : ℤ)
    (hord : ∀ k : ℤ, k • G0 = 0 → n ∣ k) :
    (∀ (Q : G) (d a a_inv b d' : ℤ),
      Q = d • G0 → n ∣ (a * a_inv - 1) →
      let Q' := a • Q + b • G0
      Q' = (a * d + b) • G0 ∧
      (d' • G0 = Q' → n ∣ (a_inv * (d' - b) - d))) ∧
    (∀ (Q : G) (d b : ℤ) (ts ws : List ℤ),
      Q = d • G0 →
      kangarooWalk G0 (b • G0) ts = kangarooWalk G0 Q ws →
      (b + ts.sum - ws.sum) • G0 = Q ∧ n ∣ (b + ts.sum - ws.sum - d)) := by
  constructor
  · intro Q d a a_inv b d' hQ hinv
    dsimp only
    have hQ' : a • Q + b • G0 = (a * d + b) • G0 := by
      rw [hQ, add_zsmul, mul_zsmul]
    refine ⟨hQ', ?_⟩
    intro hd'
    have hdiff0 : (d' - (a * d + b)) • G0 = 0 := by
      rw [sub_zsmul, hd', hQ']; abel
    have hdvd1 : n ∣ (d' - (a * d + b)) := hord _ hdiff0
    rcases hdvd1 with ⟨k1, hk1⟩
    rcases hinv with ⟨k2, hk2⟩
    refine ⟨a_inv * k1 + d * k2, ?_⟩
    calc a_inv * (d' - b) - d
        = a_inv * (d' - (a * d + b)) + d * (a * a_inv - 1) := by ring
      _ = a_inv * (n * k1) + d * (n * k2) := by rw [hk1, hk2]
      _ = n * (a_inv * k1 + d * k2) := by ring
  · intro Q d b ts ws hQ hcoll
    rw [kangarooWalk_eq, kangarooWalk_eq] at hcoll
    have hrec : (b + ts.sum - ws.sum) • G0 = Q := by
      rw [sub_zsmul, add_zsmul, hcoll]; abel
    refine ⟨hrec, ?_⟩
    apply hord
    rw [sub_zsmul, hrec, hQ]; abel

end B49G_2
