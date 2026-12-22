import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B32E_2

/-- Plonk / Plookup grand-product accumulator `Z_{i+1} = Z_i * (f_i / g_i)`. -/
def gpFold {F : Type*} [Field F] : F → List (F × F) → F
  | acc, [] => acc
  | acc, p :: ps => gpFold (acc * (p.1 / p.2)) ps

private lemma list_prod_ne_zero {F : Type*} [Field F] :
    ∀ xs : List F, (∀ x ∈ xs, x ≠ 0) → xs.prod ≠ 0
  | [], _ => one_ne_zero
  | x :: xs, h => by
    rw [List.prod_cons]
    exact mul_ne_zero (h x (List.mem_cons_self ..))
      (list_prod_ne_zero xs (fun y hy => h y (List.mem_cons_of_mem x hy)))

private lemma gpFold_scale {F : Type*} [Field F] :
    ∀ (ps : List (F × F)) (a b : F), gpFold (a * b) ps = a * gpFold b ps
  | [], _, _ => rfl
  | p :: ps, a, b => by
    unfold gpFold
    rw [mul_assoc, gpFold_scale ps a (b * (p.1 / p.2))]

private lemma gpFold_telescope {F : Type*} [Field F] :
    ∀ (ps : List (F × F)) (acc : F), (∀ p ∈ ps, p.2 ≠ 0) →
      gpFold acc ps * (ps.map Prod.snd).prod = acc * (ps.map Prod.fst).prod
  | [], acc, _ => by simp [gpFold]
  | p :: ps, acc, hne => by
    have hp2 : p.2 ≠ 0 := hne p (List.mem_cons_self ..)
    have htail : ∀ q ∈ ps, q.2 ≠ 0 := fun q hq => hne q (List.mem_cons_of_mem p hq)
    simp only [gpFold, List.map_cons, List.prod_cons]
    calc gpFold (acc * (p.1 / p.2)) ps * (p.2 * (ps.map Prod.snd).prod)
        = (gpFold (acc * (p.1 / p.2)) ps * (ps.map Prod.snd).prod) * p.2 := by ring
      _ = (acc * (p.1 / p.2) * (ps.map Prod.fst).prod) * p.2 := by
            rw [gpFold_telescope ps (acc * (p.1 / p.2)) htail]
      _ = acc * ((p.1 / p.2) * p.2) * (ps.map Prod.fst).prod := by ring
      _ = acc * p.1 * (ps.map Prod.fst).prod := by rw [div_mul_cancel₀ p.1 hp2]
      _ = acc * (p.1 * (ps.map Prod.fst).prod) := by ring

/-- Plookup / Plonk Grand-Product Accumulator Telescoping, Closure Criterion, Multiplicativity &
    Adjacent-Swap Permutation Invariance Theorem over ANY `Field F`. -/
theorem plookup_plonk_grand_product_telescoping {F : Type*} [Field F] :
    (∀ (ps : List (F × F)) (acc : F), (∀ p ∈ ps, p.2 ≠ 0) →
      gpFold acc ps * (ps.map Prod.snd).prod = acc * (ps.map Prod.fst).prod) ∧
    (∀ (ps : List (F × F)), (∀ p ∈ ps, p.2 ≠ 0) →
      (gpFold 1 ps = 1 ↔ (ps.map Prod.fst).prod = (ps.map Prod.snd).prod)) ∧
    (∀ (ps qs : List (F × F)), gpFold 1 (ps ++ qs) = gpFold 1 ps * gpFold 1 qs) ∧
    (∀ (a b : F × F) (rest : List (F × F)),
      gpFold 1 (a :: b :: rest) = gpFold 1 (b :: a :: rest)) := by
  refine ⟨gpFold_telescope, ?_, ?_, ?_⟩
  · intro ps hne
    have htele := gpFold_telescope ps 1 hne
    rw [one_mul] at htele
    have hprod_ne : (ps.map Prod.snd).prod ≠ 0 := by
      apply list_prod_ne_zero
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      exact hne p hp
    constructor
    · intro h1; rw [h1, one_mul] at htele; exact htele.symm
    · intro heq
      apply mul_right_cancel₀ hprod_ne
      rw [htele, one_mul, heq]
  · intro ps qs
    have happ : ∀ (l1 l2 : List (F × F)) (acc : F),
        gpFold acc (l1 ++ l2) = gpFold (gpFold acc l1) l2 := by
      intro l1
      induction l1 with
      | nil => intro l2 acc; rfl
      | cons p t ih => intro l2 acc; exact ih l2 (acc * (p.1 / p.2))
    rw [happ ps qs 1]
    have h1 : gpFold 1 ps = gpFold 1 ps * 1 := (mul_one _).symm
    conv_lhs => rw [h1]
    exact gpFold_scale qs (gpFold 1 ps) 1
  · intro a b rest
    simp only [gpFold]
    have hcomm : 1 * (a.1 / a.2) * (b.1 / b.2) = 1 * (b.1 / b.2) * (a.1 / a.2) := by ring
    rw [hcomm]

end B32E_2
