import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B56H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eNorm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2
def eIsUnit (z : ℤ × ℤ) : Prop := eNorm z = 1
def eIrred (z : ℤ × ℤ) : Prop := 1 < eNorm z ∧ ∀ x y : ℤ × ℤ, z = eMul x y → eIsUnit x ∨ eIsUnit y

def eProd : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (1, 0)
  | q :: qs => eMul q (eProd qs)

private theorem eMul_assoc (x y z : ℤ × ℤ) : eMul (eMul x y) z = eMul x (eMul y z) := by
  unfold eMul; apply Prod.ext <;> ring

private theorem eOne_mul (z : ℤ × ℤ) : eMul (1, 0) z = z := by
  rcases z with ⟨a, b⟩; unfold eMul; apply Prod.ext <;> ring

private theorem eNorm_mul (x y : ℤ × ℤ) : eNorm (eMul x y) = eNorm x * eNorm y := by
  unfold eNorm eMul; ring

private theorem eNorm_nonneg (z : ℤ × ℤ) : 0 ≤ eNorm z := by
  unfold eNorm
  have h : 4 * (z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2) = (2 * z.1 - z.2) ^ 2 + 3 * z.2 ^ 2 := by ring
  nlinarith [sq_nonneg (2 * z.1 - z.2), sq_nonneg z.2]

private theorem eProd_append (L1 L2 : List (ℤ × ℤ)) :
    eProd (L1 ++ L2) = eMul (eProd L1) (eProd L2) := by
  induction L1 with
  | nil => simp [eProd, eOne_mul]
  | cons q qs ih => simp only [List.cons_append, eProd, ih, eMul_assoc]

private theorem eNorm_eProd (L : List (ℤ × ℤ)) :
    eNorm (eProd L) = (L.map eNorm).prod := by
  induction L with
  | nil => unfold eProd eNorm; simp
  | cons q qs ih => simp only [eProd, List.map_cons, List.prod_cons, eNorm_mul, ih]

/-- Eisenstein `j = 0` CM Ring `ℤ[ω]` Complete Irreducible Factorization Existence &
    Norm-Product Conservation Theorem (via `Nat.strongRecOn`). -/
theorem eisenstein_irreducible_factorization_existence :
    (∀ L : List (ℤ × ℤ), eNorm (eProd L) = (L.map eNorm).prod) ∧
    (∀ z : ℤ × ℤ, Nat.Prime (eNorm z).toNat → eIrred z) ∧
    (∀ z : ℤ × ℤ, 1 < eNorm z →
      ∃ L : List (ℤ × ℤ), L ≠ [] ∧ (∀ q ∈ L, eIrred q) ∧ z = eProd L ∧ eNorm z = (L.map eNorm).prod) := by
  refine ⟨eNorm_eProd, ?_, ?_⟩
  · intro z hp
    have hnn := eNorm_nonneg z
    have hgt1 : 1 < eNorm z := by
      have hp1 : 1 < (eNorm z).toNat := hp.one_lt
      omega
    refine ⟨hgt1, fun x y hxy => ?_⟩
    have hnx := eNorm_nonneg x
    have hny := eNorm_nonneg y
    have hprod : eNorm z = eNorm x * eNorm y := by rw [hxy, eNorm_mul]
    have hnat : (eNorm z).toNat = (eNorm x).toNat * (eNorm y).toNat := by
      have hx : ((eNorm x).toNat : ℤ) = eNorm x := Int.toNat_of_nonneg hnx
      have hy : ((eNorm y).toNat : ℤ) = eNorm y := Int.toNat_of_nonneg hny
      have hz : ((eNorm z).toNat : ℤ) = eNorm z := Int.toNat_of_nonneg hnn
      have hcast : ((eNorm z).toNat : ℤ) = (((eNorm x).toNat * (eNorm y).toNat : ℕ) : ℤ) := by
        push_cast; rw [hx, hy, hz]; exact hprod
      exact Int.ofNat.inj hcast
    have hdvd : (eNorm x).toNat ∣ (eNorm z).toNat := ⟨(eNorm y).toNat, hnat⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with hx1 | hxz
    · left; unfold eIsUnit; omega
    · right
      have hy1 : (eNorm y).toNat = 1 := by
        have hpos : 0 < (eNorm z).toNat := hp.pos
        rw [hxz] at hnat
        exact Nat.eq_of_mul_eq_mul_left hpos (by omega)
      unfold eIsUnit; omega
  · have haux : ∀ m : ℕ, ∀ z : ℤ × ℤ, (eNorm z).toNat = m → 1 < eNorm z →
        ∃ L : List (ℤ × ℤ), L ≠ [] ∧ (∀ q ∈ L, eIrred q) ∧ z = eProd L ∧ eNorm z = (L.map eNorm).prod := by
      intro m
      refine Nat.strongRecOn m (fun m ih z hm hgt1 => ?_)
      by_cases hir : eIrred z
      · refine ⟨[z], by simp, ?_, ?_, ?_⟩
        · intro q hq; simp at hq; rw [hq]; exact hir
        · rcases z with ⟨a, b⟩; simp [eProd, eMul]
        · simp [eNorm_eProd]
      · have hcomp : ∃ x y : ℤ × ℤ, z = eMul x y ∧ ¬ eIsUnit x ∧ ¬ eIsUnit y := by
          by_contra hno
          apply hir
          refine ⟨hgt1, fun x y hxy => ?_⟩
          by_contra hnot
          exact hno ⟨x, y, hxy, fun hx => hnot (Or.inl hx), fun hy => hnot (Or.inr hy)⟩
        obtain ⟨x, y, hxy, hxnu, hynu⟩ := hcomp
        have hprod : eNorm z = eNorm x * eNorm y := by rw [hxy, eNorm_mul]
        have hnx := eNorm_nonneg x
        have hny := eNorm_nonneg y
        have hx0 : eNorm x ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; omega
        have hy0 : eNorm y ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod; omega
        unfold eIsUnit at hxnu hynu
        have hxgt : 1 < eNorm x := by omega
        have hygt : 1 < eNorm y := by omega
        have hxlt_z : eNorm x < eNorm z := by nlinarith
        have hylt_z : eNorm y < eNorm z := by nlinarith
        have hxlt : (eNorm x).toNat < m := by omega
        have hylt : (eNorm y).toNat < m := by omega
        obtain ⟨Lx, hLxne, hLxir, hLxprod, _⟩ := ih (eNorm x).toNat hxlt x rfl hxgt
        obtain ⟨Ly, _, hLyir, hLyprod, _⟩ := ih (eNorm y).toNat hylt y rfl hygt
        have hprod_eq : z = eProd (Lx ++ Ly) := by rw [eProd_append, ← hLxprod, ← hLyprod, hxy]
        refine ⟨Lx ++ Ly, ?_, ?_, hprod_eq, ?_⟩
        · intro hnil; exact hLxne (List.append_eq_nil_iff.mp hnil).1
        · intro q hq
          rcases List.mem_append.mp hq with h1 | h2
          · exact hLxir q h1
          · exact hLyir q h2
        · rw [hprod_eq, eNorm_eProd]
    intro z hgt1
    exact haux (eNorm z).toNat z rfl hgt1

end B56H_2
