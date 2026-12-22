import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B62G_1

open Finset

private theorem sum_smul_g {α F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (s : Finset α) (f : α → F) (P : G) :
    (∑ i ∈ s, f i) • P = ∑ i ∈ s, f i • P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, add_smul, ih]

/-- `Pointcheval-Sanders` (CT-RSA 2016) Multi-Message Randomizable Blind Signatures & Selective Disclosure
    over ANY `Field F` and Bilinear Pairing `e : G1 → G2 → GT`. -/
theorem pointcheval_sanders_multimsg_sigs
    {ι F G1 G2 GT : Type*} [DecidableEq ι] [Field F]
    [AddCommGroup G1] [Module F G1] [AddCommGroup G2] [Module F G2] [CommGroup GT]
    (I : Finset ι) (g1 : G1) (g2 : G2) (e : G1 → G2 → GT)
    (haddR : ∀ P Q R, e P (Q + R) = e P Q * e P R)
    (hpow : ∀ a b : F, e (a • g1) (b • g2) = e ((a * b) • g1) g2)
    (x : F) (y m : ι → F) (h : F) :
    let X2 : G2 := x • g2
    let Y2 : ι → G2 := fun i => y i • g2
    let σ1 : G1 := h • g1
    let s : F := x + ∑ i ∈ I, y i * m i
    let σ2 : G1 := s • σ1
    (e σ1 (X2 + ∑ i ∈ I, m i • Y2 i) = e σ2 g2) ∧
    (∀ r : F, e (r • σ1) (X2 + ∑ i ∈ I, m i • Y2 i) = e (r • σ2) g2) ∧
    (∀ t : F, ((x + t + ∑ i ∈ I, y i * m i) • σ1) - t • σ1 = σ2) ∧
    (∀ (D H : Finset ι), Disjoint D H → D ∪ H = I → ∀ t : F,
      e σ1 (X2 + ∑ i ∈ D, m i • Y2 i) * e σ1 (t • g2 + ∑ i ∈ H, m i • Y2 i) =
        e (σ2 + t • σ1) g2) := by
  dsimp only
  set σ1 : G1 := h • g1
  set s : F := x + ∑ i ∈ I, y i * m i
  set σ2 : G1 := s • σ1
  have hpk : x • g2 + ∑ i ∈ I, m i • (y i • g2) = s • g2 := by
    have hsum : ∑ i ∈ I, m i • (y i • g2) = (∑ i ∈ I, y i * m i) • g2 := by
      rw [sum_smul_g]
      refine sum_congr rfl fun i _ => by rw [← mul_smul, mul_comm]
    rw [hsum, ← add_smul]
  have hver : e σ1 (x • g2 + ∑ i ∈ I, m i • (y i • g2)) = e σ2 g2 := by
    rw [hpk]
    dsimp only [σ1, σ2]
    rw [hpow h s, ← mul_smul, mul_comm s h]
  refine ⟨hver, ?_, ?_, ?_⟩
  · intro r
    rw [hpk]
    dsimp only [σ1, σ2]
    rw [← mul_smul, ← mul_smul, ← mul_smul, hpow (r * h) s]
    congr 2; ring
  · intro t
    dsimp only [σ2, s]
    have h1 : x + t + ∑ i ∈ I, y i * m i = (x + ∑ i ∈ I, y i * m i) + t := by ring
    rw [h1, add_smul]; abel
  · intro D H hdisj hunion t
    rw [← haddR]
    have hrhs : (x • g2 + ∑ i ∈ D, m i • (y i • g2)) + (t • g2 + ∑ i ∈ H, m i • (y i • g2)) = (s + t) • g2 := by
      have hpart : (∑ i ∈ D, m i • (y i • g2)) + (∑ i ∈ H, m i • (y i • g2)) = ∑ i ∈ I, m i • (y i • g2) := by
        rw [← sum_union hdisj, hunion]
      have hcomb : (x • g2 + ∑ i ∈ D, m i • (y i • g2)) + (t • g2 + ∑ i ∈ H, m i • (y i • g2)) =
          (x • g2 + ∑ i ∈ I, m i • (y i • g2)) + t • g2 := by
        rw [← hpart]; abel
      rw [hcomb, hpk, ← add_smul]
    rw [hrhs]
    dsimp only [σ1, σ2]
    rw [hpow h (s + t), ← add_smul, ← mul_smul, mul_comm (s + t) h]

end B62G_1
