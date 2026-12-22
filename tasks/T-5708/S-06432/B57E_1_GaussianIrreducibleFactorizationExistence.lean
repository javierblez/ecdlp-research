import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B57E_1

def gMul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def gNorm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + z.2 ^ 2
def gIsUnit (z : ℤ × ℤ) : Prop := gNorm z = 1
def gIrred (z : ℤ × ℤ) : Prop := 1 < gNorm z ∧ ∀ x y : ℤ × ℤ, z = gMul x y → gIsUnit x ∨ gIsUnit y

def gProd : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (1, 0)
  | q :: qs => gMul q (gProd qs)

private theorem gMul_assoc (x y z : ℤ × ℤ) : gMul (gMul x y) z = gMul x (gMul y z) := by
  unfold gMul; apply Prod.ext <;> ring

private theorem gOne_mul (z : ℤ × ℤ) : gMul (1, 0) z = z := by
  rcases z with ⟨a, b⟩; unfold gMul; apply Prod.ext <;> ring

private theorem gNorm_mul (x y : ℤ × ℤ) : gNorm (gMul x y) = gNorm x * gNorm y := by
  unfold gNorm gMul; ring

private theorem gNorm_nonneg (z : ℤ × ℤ) : 0 ≤ gNorm z := by
  unfold gNorm; nlinarith [sq_nonneg z.1, sq_nonneg z.2]

private theorem gProd_append (L1 L2 : List (ℤ × ℤ)) :
    gProd (L1 ++ L2) = gMul (gProd L1) (gProd L2) := by
  induction L1 with
  | nil => simp [gProd, gOne_mul]
  | cons q qs ih => simp only [List.cons_append, gProd, ih, gMul_assoc]

private theorem gNorm_gProd (L : List (ℤ × ℤ)) :
    gNorm (gProd L) = (L.map gNorm).prod := by
  induction L with
  | nil => unfold gProd gNorm; simp
  | cons q qs ih => simp only [gProd, List.map_cons, List.prod_cons, gNorm_mul, ih]

/-- Gaussian `j = 1728` CM Ring `ℤ[i]` Complete Irreducible Factorization Existence &
    Norm-Product Conservation Theorem (via `Nat.strongRecOn`). -/
theorem gaussian_irreducible_factorization_existence :
    (∀ L : List (ℤ × ℤ), gNorm (gProd L) = (L.map gNorm).prod) ∧
    (∀ z : ℤ × ℤ, Nat.Prime (gNorm z).toNat → gIrred z) ∧
    (∀ z : ℤ × ℤ, 1 < gNorm z →
      ∃ L : List (ℤ × ℤ), L ≠ [] ∧ (∀ q ∈ L, gIrred q) ∧ z = gProd L ∧ gNorm z = (L.map gNorm).prod) := by
  refine ⟨gNorm_gProd, ?_, ?_⟩
  · intro z hp
    have hnn := gNorm_nonneg z
    have hgt1 : 1 < gNorm z := by
      have hp1 : 1 < (gNorm z).toNat := hp.one_lt
      omega
    refine ⟨hgt1, fun x y hxy => ?_⟩
    have hnx := gNorm_nonneg x
    have hny := gNorm_nonneg y
    have hprod : gNorm z = gNorm x * gNorm y := by rw [hxy, gNorm_mul]
    have hnat : (gNorm z).toNat = (gNorm x).toNat * (gNorm y).toNat := by
      have hx : ((gNorm x).toNat : ℤ) = gNorm x := Int.toNat_of_nonneg hnx
      have hy : ((gNorm y).toNat : ℤ) = gNorm y := Int.toNat_of_nonneg hny
      have hz : ((gNorm z).toNat : ℤ) = gNorm z := Int.toNat_of_nonneg hnn
      have hcast : ((gNorm z).toNat : ℤ) = (((gNorm x).toNat * (gNorm y).toNat : ℕ) : ℤ) := by
        push_cast; rw [hx, hy, hz]; exact hprod
      exact Int.ofNat.inj hcast
    have hdvd : (gNorm x).toNat ∣ (gNorm z).toNat := ⟨(gNorm y).toNat, hnat⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with hx1 | hxz
    · left; unfold gIsUnit; omega
    · right
      have hy1 : (gNorm y).toNat = 1 := by
        have hpos : 0 < (gNorm z).toNat := hp.pos
        rw [hxz] at hnat
        exact Nat.eq_of_mul_eq_mul_left hpos (by omega)
      unfold gIsUnit; omega
  · have haux : ∀ m : ℕ, ∀ z : ℤ × ℤ, (gNorm z).toNat = m → 1 < gNorm z →
        ∃ L : List (ℤ × ℤ), L ≠ [] ∧ (∀ q ∈ L, gIrred q) ∧ z = gProd L ∧ gNorm z = (L.map gNorm).prod := by
      intro m
      refine Nat.strongRecOn m (fun m ih z hm hgt1 => ?_)
      by_cases hir : gIrred z
      · refine ⟨[z], by simp, ?_, ?_, ?_⟩
        · intro q hq; simp at hq; rw [hq]; exact hir
        · rcases z with ⟨a, b⟩; simp [gProd, gMul]
        · simp
      · have hcomp : ∃ x y : ℤ × ℤ, z = gMul x y ∧ ¬ gIsUnit x ∧ ¬ gIsUnit y := by
          by_contra hno
          apply hir
          refine ⟨hgt1, fun x y hxy => ?_⟩
          by_contra hnot
          exact hno ⟨x, y, hxy, fun hx => hnot (Or.inl hx), fun hy => hnot (Or.inr hy)⟩
        obtain ⟨x, y, hxy, hxnu, hynu⟩ := hcomp
        have hprod : gNorm z = gNorm x * gNorm y := by rw [hxy, gNorm_mul]
        have hnx := gNorm_nonneg x
        have hny := gNorm_nonneg y
        have hx0 : gNorm x ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; omega
        have hy0 : gNorm y ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod; omega
        unfold gIsUnit at hxnu hynu
        have hxgt : 1 < gNorm x := by omega
        have hygt : 1 < gNorm y := by omega
        have hxlt_z : gNorm x < gNorm z := by nlinarith
        have hylt_z : gNorm y < gNorm z := by nlinarith
        have hxlt : (gNorm x).toNat < m := by omega
        have hylt : (gNorm y).toNat < m := by omega
        obtain ⟨Lx, hLxne, hLxir, hLxprod, _⟩ := ih (gNorm x).toNat hxlt x rfl hxgt
        obtain ⟨Ly, _, hLyir, hLyprod, _⟩ := ih (gNorm y).toNat hylt y rfl hygt
        have hprod_eq : z = gProd (Lx ++ Ly) := by rw [gProd_append, ← hLxprod, ← hLyprod, hxy]
        refine ⟨Lx ++ Ly, ?_, ?_, hprod_eq, ?_⟩
        · intro hnil; exact hLxne (List.append_eq_nil_iff.mp hnil).1
        · intro q hq
          rcases List.mem_append.mp hq with h1 | h2
          · exact hLxir q h1
          · exact hLyir q h2
        · rw [hprod_eq, gNorm_gProd]
    intro z hgt1
    exact haux (gNorm z).toNat z rfl hgt1

end B57E_1
