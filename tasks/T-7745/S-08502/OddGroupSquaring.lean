import Mathlib

open scoped Classical

namespace OddGroupSquaring

/-- On a finite commutative group of odd order, the squaring map is
injective. -/
theorem sq_injective {G : Type*} [CommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) :
    Function.Injective (fun x : G => x * x) := by
  intro x y hxy
  change x * x = y * y at hxy
  let z : G := x * y⁻¹
  have hz2 : z * z = 1 := by
    dsimp [z]
    calc x * y⁻¹ * (x * y⁻¹) = (x * x) * (y⁻¹ * y⁻¹) := by
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = (x * x) * (y * y)⁻¹ := by rw [mul_inv_rev]
      _ = (y * y) * (y * y)⁻¹ := by rw [hxy]
      _ = 1 := mul_inv_cancel (y * y)
  have hzpow : z ^ 2 = 1 := by simpa [pow_two] using hz2
  have hzdvd : orderOf z ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hzpow
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hzdvd with h1 | h2
  · have hz1 : z = 1 := orderOf_eq_one_iff.mp h1
    have hz1' : x * y⁻¹ = 1 := by simpa [z] using hz1
    calc x = x * 1 := (mul_one x).symm
      _ = x * (y⁻¹ * y) := by rw [inv_mul_cancel y]
      _ = (x * y⁻¹) * y := by group
      _ = 1 * y := by rw [hz1']
      _ = y := one_mul y
  · exfalso
    have hzcard : orderOf z ∣ Fintype.card G := orderOf_dvd_card
    rw [h2] at hzcard
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hzcard)

/-- On a finite commutative group of odd order, the squaring map is a
bijection. -/
theorem sq_bijective {G : Type*} [CommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) :
    Function.Bijective (fun x : G => x * x) := by
  have hinj : Function.Injective (fun x : G => x * x) := sq_injective hodd
  exact ⟨hinj, (Finite.injective_iff_surjective).mp hinj⟩

/-- Every element of a finite commutative group of odd order has a unique
square root. -/
theorem exists_unique_sq_eq {G : Type*} [CommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (a : G) :
    ∃! x : G, x * x = a := by
  have hbij : Function.Bijective (fun x : G => x * x) := sq_bijective hodd
  obtain ⟨x, hx⟩ := hbij.2 a
  refine ⟨x, hx, ?_⟩
  intro y hy
  exact hbij.1 (hy.trans hx.symm)

end OddGroupSquaring
