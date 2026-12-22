import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B59E_2

def d11Mul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def d11Norm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + z.1 * z.2 + 3 * z.2 ^ 2
def d11IsUnit (z : ℤ × ℤ) : Prop := d11Norm z = 1
def d11Irred (z : ℤ × ℤ) : Prop := 1 < d11Norm z ∧ ∀ x y : ℤ × ℤ, z = d11Mul x y → d11IsUnit x ∨ d11IsUnit y

def d11Prod : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (1, 0)
  | q :: qs => d11Mul q (d11Prod qs)

private theorem d11Mul_assoc (x y z : ℤ × ℤ) : d11Mul (d11Mul x y) z = d11Mul x (d11Mul y z) := by
  unfold d11Mul; apply Prod.ext <;> ring

private theorem d11One_mul (z : ℤ × ℤ) : d11Mul (1, 0) z = z := by
  rcases z with ⟨a, b⟩; unfold d11Mul; apply Prod.ext <;> ring

private theorem d11Norm_mul (x y : ℤ × ℤ) : d11Norm (d11Mul x y) = d11Norm x * d11Norm y := by
  unfold d11Norm d11Mul; ring

private theorem d11Norm_nonneg (z : ℤ × ℤ) : 0 ≤ d11Norm z := by
  unfold d11Norm; nlinarith [sq_nonneg (2 * z.1 + z.2), sq_nonneg z.2]

private theorem d11Prod_append (L1 L2 : List (ℤ × ℤ)) :
    d11Prod (L1 ++ L2) = d11Mul (d11Prod L1) (d11Prod L2) := by
  induction L1 with
  | nil => simp [d11Prod, d11One_mul]
  | cons q qs ih => simp only [List.cons_append, d11Prod, ih, d11Mul_assoc]

private theorem d11Norm_d11Prod (L : List (ℤ × ℤ)) :
    d11Norm (d11Prod L) = (L.map d11Norm).prod := by
  induction L with
  | nil => unfold d11Prod d11Norm; simp
  | cons q qs ih => simp only [d11Prod, List.map_cons, List.prod_cons, d11Norm_mul, ih]

/-- Heegner `D = -11` (`j = -32768`) CM Ring `ℤ[(1+√-11)/2]` Complete Irreducible Factorization Existence &
    Norm-Product Conservation Theorem (via `Nat.strongRecOn`). -/
theorem heegner_d11_irreducible_factorization_existence :
    (∀ L : List (ℤ × ℤ), d11Norm (d11Prod L) = (L.map d11Norm).prod) ∧
    (∀ z : ℤ × ℤ, Nat.Prime (d11Norm z).toNat → d11Irred z) ∧
    (∀ z : ℤ × ℤ, 1 < d11Norm z →
      ∃ L : List (ℤ × ℤ), L ≠ [] ∧ (∀ q ∈ L, d11Irred q) ∧ z = d11Prod L ∧ d11Norm z = (L.map d11Norm).prod) := by
  refine ⟨d11Norm_d11Prod, ?_, ?_⟩
  · intro z hp
    have hnn := d11Norm_nonneg z
    have hgt1 : 1 < d11Norm z := by
      have hp1 : 1 < (d11Norm z).toNat := hp.one_lt
      omega
    refine ⟨hgt1, fun x y hxy => ?_⟩
    have hnx := d11Norm_nonneg x
    have hny := d11Norm_nonneg y
    have hprod : d11Norm z = d11Norm x * d11Norm y := by rw [hxy, d11Norm_mul]
    have hnat : (d11Norm z).toNat = (d11Norm x).toNat * (d11Norm y).toNat := by
      have hx : ((d11Norm x).toNat : ℤ) = d11Norm x := Int.toNat_of_nonneg hnx
      have hy : ((d11Norm y).toNat : ℤ) = d11Norm y := Int.toNat_of_nonneg hny
      have hz : ((d11Norm z).toNat : ℤ) = d11Norm z := Int.toNat_of_nonneg hnn
      have hcast : ((d11Norm z).toNat : ℤ) = (((d11Norm x).toNat * (d11Norm y).toNat : ℕ) : ℤ) := by
        push_cast; rw [hx, hy, hz]; exact hprod
      exact Int.ofNat.inj hcast
    have hdvd : (d11Norm x).toNat ∣ (d11Norm z).toNat := ⟨(d11Norm y).toNat, hnat⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with hx1 | hxz
    · left; unfold d11IsUnit; omega
    · right
      have hy1 : (d11Norm y).toNat = 1 := by
        have hpos : 0 < (d11Norm z).toNat := hp.pos
        rw [hxz] at hnat
        exact Nat.eq_of_mul_eq_mul_left hpos (by omega)
      unfold d11IsUnit; omega
  · have haux : ∀ m : ℕ, ∀ z : ℤ × ℤ, (d11Norm z).toNat = m → 1 < d11Norm z →
        ∃ L : List (ℤ × ℤ), L ≠ [] ∧ (∀ q ∈ L, d11Irred q) ∧ z = d11Prod L ∧ d11Norm z = (L.map d11Norm).prod := by
      intro m
      refine Nat.strongRecOn m (fun m ih z hm hgt1 => ?_)
      by_cases hir : d11Irred z
      · refine ⟨[z], by simp, ?_, ?_, ?_⟩
        · intro q hq; simp at hq; rw [hq]; exact hir
        · rcases z with ⟨a, b⟩; simp [d11Prod, d11Mul]
        · simp
      · have hcomp : ∃ x y : ℤ × ℤ, z = d11Mul x y ∧ ¬ d11IsUnit x ∧ ¬ d11IsUnit y := by
          by_contra hno
          apply hir
          refine ⟨hgt1, fun x y hxy => ?_⟩
          by_contra hnot
          exact hno ⟨x, y, hxy, fun hx => hnot (Or.inl hx), fun hy => hnot (Or.inr hy)⟩
        obtain ⟨x, y, hxy, hxnu, hynu⟩ := hcomp
        have hprod : d11Norm z = d11Norm x * d11Norm y := by rw [hxy, d11Norm_mul]
        have hnx := d11Norm_nonneg x
        have hny := d11Norm_nonneg y
        have hx0 : d11Norm x ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; omega
        have hy0 : d11Norm y ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod; omega
        unfold d11IsUnit at hxnu hynu
        have hxgt : 1 < d11Norm x := by omega
        have hygt : 1 < d11Norm y := by omega
        have hxlt_z : d11Norm x < d11Norm z := by nlinarith
        have hylt_z : d11Norm y < d11Norm z := by nlinarith
        have hxlt : (d11Norm x).toNat < m := by omega
        have hylt : (d11Norm y).toNat < m := by omega
        obtain ⟨Lx, hLxne, hLxir, hLxprod, _⟩ := ih (d11Norm x).toNat hxlt x rfl hxgt
        obtain ⟨Ly, _, hLyir, hLyprod, _⟩ := ih (d11Norm y).toNat hylt y rfl hygt
        have hprod_eq : z = d11Prod (Lx ++ Ly) := by rw [d11Prod_append, ← hLxprod, ← hLyprod, hxy]
        refine ⟨Lx ++ Ly, ?_, ?_, hprod_eq, ?_⟩
        · intro hnil; exact hLxne (List.append_eq_nil_iff.mp hnil).1
        · intro q hq
          rcases List.mem_append.mp hq with h1 | h2
          · exact hLxir q h1
          · exact hLyir q h2
        · rw [hprod_eq, d11Norm_d11Prod]
    intro z hgt1
    exact haux (d11Norm z).toNat z rfl hgt1

end B59E_2
