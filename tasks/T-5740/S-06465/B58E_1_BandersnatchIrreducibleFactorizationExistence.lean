import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B58E_1

def d8Mul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def d8Norm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + 2 * z.2 ^ 2
def d8IsUnit (z : ℤ × ℤ) : Prop := d8Norm z = 1
def d8Irred (z : ℤ × ℤ) : Prop := 1 < d8Norm z ∧ ∀ x y : ℤ × ℤ, z = d8Mul x y → d8IsUnit x ∨ d8IsUnit y

def d8Prod : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (1, 0)
  | q :: qs => d8Mul q (d8Prod qs)

private theorem d8Mul_assoc (x y z : ℤ × ℤ) : d8Mul (d8Mul x y) z = d8Mul x (d8Mul y z) := by
  unfold d8Mul; apply Prod.ext <;> ring

private theorem d8One_mul (z : ℤ × ℤ) : d8Mul (1, 0) z = z := by
  rcases z with ⟨a, b⟩; unfold d8Mul; apply Prod.ext <;> ring

private theorem d8Norm_mul (x y : ℤ × ℤ) : d8Norm (d8Mul x y) = d8Norm x * d8Norm y := by
  unfold d8Norm d8Mul; ring

private theorem d8Norm_nonneg (z : ℤ × ℤ) : 0 ≤ d8Norm z := by
  unfold d8Norm; nlinarith [sq_nonneg z.1, sq_nonneg z.2]

private theorem d8Prod_append (L1 L2 : List (ℤ × ℤ)) :
    d8Prod (L1 ++ L2) = d8Mul (d8Prod L1) (d8Prod L2) := by
  induction L1 with
  | nil => simp [d8Prod, d8One_mul]
  | cons q qs ih => simp only [List.cons_append, d8Prod, ih, d8Mul_assoc]

private theorem d8Norm_d8Prod (L : List (ℤ × ℤ)) :
    d8Norm (d8Prod L) = (L.map d8Norm).prod := by
  induction L with
  | nil => unfold d8Prod d8Norm; simp
  | cons q qs ih => simp only [d8Prod, List.map_cons, List.prod_cons, d8Norm_mul, ih]

/-- Bandersnatch `D = -8` (`j = 8000`) CM Ring `ℤ[√-2]` Complete Irreducible Factorization Existence &
    Norm-Product Conservation Theorem (via `Nat.strongRecOn`). -/
theorem bandersnatch_irreducible_factorization_existence :
    (∀ L : List (ℤ × ℤ), d8Norm (d8Prod L) = (L.map d8Norm).prod) ∧
    (∀ z : ℤ × ℤ, Nat.Prime (d8Norm z).toNat → d8Irred z) ∧
    (∀ z : ℤ × ℤ, 1 < d8Norm z →
      ∃ L : List (ℤ × ℤ), L ≠ [] ∧ (∀ q ∈ L, d8Irred q) ∧ z = d8Prod L ∧ d8Norm z = (L.map d8Norm).prod) := by
  refine ⟨d8Norm_d8Prod, ?_, ?_⟩
  · intro z hp
    have hnn := d8Norm_nonneg z
    have hgt1 : 1 < d8Norm z := by
      have hp1 : 1 < (d8Norm z).toNat := hp.one_lt
      omega
    refine ⟨hgt1, fun x y hxy => ?_⟩
    have hnx := d8Norm_nonneg x
    have hny := d8Norm_nonneg y
    have hprod : d8Norm z = d8Norm x * d8Norm y := by rw [hxy, d8Norm_mul]
    have hnat : (d8Norm z).toNat = (d8Norm x).toNat * (d8Norm y).toNat := by
      have hx : ((d8Norm x).toNat : ℤ) = d8Norm x := Int.toNat_of_nonneg hnx
      have hy : ((d8Norm y).toNat : ℤ) = d8Norm y := Int.toNat_of_nonneg hny
      have hz : ((d8Norm z).toNat : ℤ) = d8Norm z := Int.toNat_of_nonneg hnn
      have hcast : ((d8Norm z).toNat : ℤ) = (((d8Norm x).toNat * (d8Norm y).toNat : ℕ) : ℤ) := by
        push_cast; rw [hx, hy, hz]; exact hprod
      exact Int.ofNat.inj hcast
    have hdvd : (d8Norm x).toNat ∣ (d8Norm z).toNat := ⟨(d8Norm y).toNat, hnat⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with hx1 | hxz
    · left; unfold d8IsUnit; omega
    · right
      have hy1 : (d8Norm y).toNat = 1 := by
        have hpos : 0 < (d8Norm z).toNat := hp.pos
        rw [hxz] at hnat
        exact Nat.eq_of_mul_eq_mul_left hpos (by omega)
      unfold d8IsUnit; omega
  · have haux : ∀ m : ℕ, ∀ z : ℤ × ℤ, (d8Norm z).toNat = m → 1 < d8Norm z →
        ∃ L : List (ℤ × ℤ), L ≠ [] ∧ (∀ q ∈ L, d8Irred q) ∧ z = d8Prod L ∧ d8Norm z = (L.map d8Norm).prod := by
      intro m
      refine Nat.strongRecOn m (fun m ih z hm hgt1 => ?_)
      by_cases hir : d8Irred z
      · refine ⟨[z], by simp, ?_, ?_, ?_⟩
        · intro q hq; simp at hq; rw [hq]; exact hir
        · rcases z with ⟨a, b⟩; simp [d8Prod, d8Mul]
        · simp
      · have hcomp : ∃ x y : ℤ × ℤ, z = d8Mul x y ∧ ¬ d8IsUnit x ∧ ¬ d8IsUnit y := by
          by_contra hno
          apply hir
          refine ⟨hgt1, fun x y hxy => ?_⟩
          by_contra hnot
          exact hno ⟨x, y, hxy, fun hx => hnot (Or.inl hx), fun hy => hnot (Or.inr hy)⟩
        obtain ⟨x, y, hxy, hxnu, hynu⟩ := hcomp
        have hprod : d8Norm z = d8Norm x * d8Norm y := by rw [hxy, d8Norm_mul]
        have hnx := d8Norm_nonneg x
        have hny := d8Norm_nonneg y
        have hx0 : d8Norm x ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; omega
        have hy0 : d8Norm y ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod; omega
        unfold d8IsUnit at hxnu hynu
        have hxgt : 1 < d8Norm x := by omega
        have hygt : 1 < d8Norm y := by omega
        have hxlt_z : d8Norm x < d8Norm z := by nlinarith
        have hylt_z : d8Norm y < d8Norm z := by nlinarith
        have hxlt : (d8Norm x).toNat < m := by omega
        have hylt : (d8Norm y).toNat < m := by omega
        obtain ⟨Lx, hLxne, hLxir, hLxprod, _⟩ := ih (d8Norm x).toNat hxlt x rfl hxgt
        obtain ⟨Ly, _, hLyir, hLyprod, _⟩ := ih (d8Norm y).toNat hylt y rfl hygt
        have hprod_eq : z = d8Prod (Lx ++ Ly) := by rw [d8Prod_append, ← hLxprod, ← hLyprod, hxy]
        refine ⟨Lx ++ Ly, ?_, ?_, hprod_eq, ?_⟩
        · intro hnil; exact hLxne (List.append_eq_nil_iff.mp hnil).1
        · intro q hq
          rcases List.mem_append.mp hq with h1 | h2
          · exact hLxir q h1
          · exact hLyir q h2
        · rw [hprod_eq, d8Norm_d8Prod]
    intro z hgt1
    exact haux (d8Norm z).toNat z rfl hgt1

end B58E_1
