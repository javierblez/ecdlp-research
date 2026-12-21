import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B31F_2

/-- Montgomery backward sweep: given `acc` (prefix product before `ds`) and `invAll = (acc * ds.prod)⁻¹`,
    produces `ds.map Inv.inv` using ZERO additional inversions (`3*n` multiplications). -/
def montSweep {F : Type*} [Field F] : F → List F → F × List F
  | invAll, [] => (invAll, [])
  | invAll, d :: ds =>
    let (invPref, rest) := montSweep invAll ds
    (invPref * d, invPref * ds.prod :: rest)

/-- Wait: clean tail/prefix Montgomery batch inversion: `montRec acc ds invTotal` where
    `invTotal = (acc * ds.prod)⁻¹`, returning `(acc⁻¹, ds.map Inv.inv)`! -/
def montRec {F : Type*} [Field F] : F → List F → F → F × List F
  | _, [], invTotal => (invTotal, [])
  | acc, d :: ds, invTotal =>
    let (invAccD, tailInvs) := montRec (acc * d) ds invTotal
    (invAccD * d, (acc * invAccD) :: tailInvs)

def montBatchInv {F : Type*} [Field F] (ds : List F) : List F :=
  (montRec 1 ds ds.prod⁻¹).2

/-- Karabina (2013) Case-1 cyclotomic `g1` recovery formula `g1 = (g5^2*xi + 3*g4^2 - 2*g3) * (4*g2)⁻¹`. -/
def karabinaG1 {F : Type*} [Field F] (xi g3 g4 g5 inv4g2 : F) : F :=
  (g5 ^ 2 * xi + 3 * g4 ^ 2 - 2 * g3) * inv4g2

private lemma list_prod_ne_zero {F : Type*} [Field F] :
    ∀ ds : List F, (∀ d ∈ ds, d ≠ 0) → ds.prod ≠ 0
  | [], _ => one_ne_zero
  | d :: ds, h => by
    rw [List.prod_cons]
    exact mul_ne_zero (h d (List.mem_cons_self ..))
      (list_prod_ne_zero ds (fun x hx => h x (List.mem_cons_of_mem d hx)))

private lemma montRec_spec {F : Type*} [Field F] :
    ∀ (ds : List F) (acc : F), acc ≠ 0 → (∀ d ∈ ds, d ≠ 0) →
      montRec acc ds (acc * ds.prod)⁻¹ = (acc⁻¹, ds.map Inv.inv)
  | [], acc, _, _ => by simp [montRec]
  | d :: ds, acc, hacc, hds => by
    have hd : d ≠ 0 := hds d (List.mem_cons_self ..)
    have htail : ∀ x ∈ ds, x ≠ 0 := fun x hx => hds x (List.mem_cons_of_mem d hx)
    have haccd : acc * d ≠ 0 := mul_ne_zero hacc hd
    have heq : acc * (d :: ds).prod = (acc * d) * ds.prod := by
      rw [List.prod_cons, mul_assoc]
    simp only [montRec, heq]
    rw [montRec_spec ds (acc * d) haccd htail]
    apply Prod.ext <;> dsimp only
    · rw [mul_inv_rev, mul_comm d⁻¹ acc⁻¹, mul_assoc, inv_mul_cancel₀ hd, mul_one]
    · congr 1
      rw [mul_inv_rev, mul_comm d⁻¹ acc⁻¹, ← mul_assoc, mul_inv_cancel₀ hacc, one_mul]

/-- Montgomery Single-Inversion Batch Trick over Arbitrary `List F` & Simultaneous Karabina (2013)
    Cyclotomic `G_{Φ_6}` Decompression Theorem. -/
theorem montgomery_batch_inv_and_karabina_decompression {F : Type*} [Field F]
    (xi : F) (h2 : (2 : F) ≠ 0)
    (ds : List F) (hds : ∀ d ∈ ds, d ≠ 0)
    (items : List (F × F × F × F)) (hitems : ∀ it ∈ items, it.1 ≠ 0) :
    (montBatchInv ds = ds.map Inv.inv) ∧
    (∀ it ∈ items.zip (montBatchInv (items.map (fun x => 4 * x.1))),
      karabinaG1 xi it.1.2.1 it.1.2.2.1 it.1.2.2.2 it.2 =
        (it.1.2.2.2 ^ 2 * xi + 3 * it.1.2.2.1 ^ 2 - 2 * it.1.2.1) / (4 * it.1.1)) := by
  have hmain : ∀ l : List F, (∀ d ∈ l, d ≠ 0) → montBatchInv l = l.map Inv.inv := fun l hl => by
    unfold montBatchInv
    have h1 : (1 : F) * l.prod = l.prod := one_mul _
    rw [← h1, montRec_spec l 1 one_ne_zero hl]
  refine ⟨hmain ds hds, ?_⟩
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have hden : ∀ d ∈ items.map (fun x => 4 * x.1), d ≠ 0 := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨x, hx, rfl⟩
    exact mul_ne_zero h4 (hitems x hx)
  rw [hmain _ hden]
  intro it hit
  have hzip : ∀ (l : List (F × F × F × F)) (x : (F × F × F × F) × F),
      x ∈ l.zip ((l.map (fun y => 4 * y.1)).map Inv.inv) → x.2 = (4 * x.1.1)⁻¹ := by
    intro l
    induction l with
    | nil => intro x hx; simp at hx
    | cons a t ih =>
      intro x hx
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | htail
      · rfl
      · exact ih x htail
  have hinv := hzip items it hit
  unfold karabinaG1
  rw [hinv, div_eq_mul_inv]

end B31F_2
