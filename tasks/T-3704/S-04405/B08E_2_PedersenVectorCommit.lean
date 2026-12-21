import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B08E_2

open Finset

/-- Arbitrary-length Pedersen vector commitment over any `AddCommGroup G`. -/
def pedersenVec {ι G : Type*} [AddCommGroup G]
    (I : Finset ι) (Gs : ι → G) (H : G) (v : ι → ℤ) (r : ℤ) : G :=
  (∑ i ∈ I, v i • Gs i) + r • H

/-- Exact additive homomorphism of Pedersen vector commitments over arbitrary `Finset I`. -/
theorem pedersenVec_add {ι G : Type*} [AddCommGroup G]
    (I : Finset ι) (Gs : ι → G) (H : G) (v1 v2 : ι → ℤ) (r1 r2 : ℤ) :
    pedersenVec I Gs H v1 r1 + pedersenVec I Gs H v2 r2 =
      pedersenVec I Gs H (fun i => v1 i + v2 i) (r1 + r2) := by
  unfold pedersenVec
  have hsum : (∑ i ∈ I, v1 i • Gs i) + (∑ i ∈ I, v2 i • Gs i) =
      ∑ i ∈ I, (v1 i + v2 i) • Gs i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [add_zsmul]
  rw [add_zsmul]
  calc
    (∑ i ∈ I, v1 i • Gs i) + r1 • H + ((∑ i ∈ I, v2 i • Gs i) + r2 • H)
        = ((∑ i ∈ I, v1 i • Gs i) + (∑ i ∈ I, v2 i • Gs i)) + (r1 • H + r2 • H) := by abel
    _ = (∑ i ∈ I, (v1 i + v2 i) • Gs i) + (r1 • H + r2 • H) := by rw [hsum]

/-- Binding-to-discrete-log-relation reduction: any two openings `(v1, r1)` and `(v2, r2)`
    to the same Pedersen vector commitment yield an explicit linear relation
    `∑ i ∈ I, (v1 i - v2 i) • Gs i + (r1 - r2) • H = 0`. -/
theorem pedersenVec_binding_relation {ι G : Type*} [AddCommGroup G]
    (I : Finset ι) (Gs : ι → G) (H : G) (v1 v2 : ι → ℤ) (r1 r2 : ℤ)
    (hcol : pedersenVec I Gs H v1 r1 = pedersenVec I Gs H v2 r2) :
    (∑ i ∈ I, (v1 i - v2 i) • Gs i) + (r1 - r2) • H = 0 := by
  unfold pedersenVec at hcol
  have hsub := congrArg (· - ((∑ i ∈ I, v2 i • Gs i) + r2 • H)) hcol
  rw [sub_self] at hsub
  have hdiff : (∑ i ∈ I, v1 i • Gs i) - (∑ i ∈ I, v2 i • Gs i) =
      ∑ i ∈ I, (v1 i - v2 i) • Gs i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [sub_zsmul]
    abel
  have hr : r1 • H - r2 • H = (r1 - r2) • H := by
    rw [sub_zsmul]; abel
  calc
    (∑ i ∈ I, (v1 i - v2 i) • Gs i) + (r1 - r2) • H
        = ((∑ i ∈ I, v1 i • Gs i) - (∑ i ∈ I, v2 i • Gs i)) + (r1 • H - r2 • H) := by rw [hdiff, hr]
    _ = ((∑ i ∈ I, v1 i • Gs i) + r1 • H) - ((∑ i ∈ I, v2 i • Gs i) + r2 • H) := by abel
    _ = 0 := hsub

end B08E_2
