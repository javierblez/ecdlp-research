import Mathlib

namespace FiberLift

/-- Data for an exact sequence `0 → K → G → H → 0` of additive abelian groups
with an isomorphism `ψ : K ≃+ ZMod m`, `r`-torsion in `H`, and `Coprime r m`. -/
structure Setup (K G H : Type*) [AddCommGroup K] [AddCommGroup G] [AddCommGroup H]
    (r m : ℕ) where
  pi : G →+ H
  i : K →+ G
  psi : K ≃+ ZMod m
  pi_surj : Function.Surjective pi
  i_inj : Function.Injective i
  pi_i : ∀ k : K, pi (i k) = 0
  exact : ∀ g : G, pi g = 0 → ∃ k : K, i k = g
  r_torsion : ∀ h : H, r • h = 0
  coprime : Nat.Coprime r m

namespace Setup

variable {K G H : Type*} [AddCommGroup K] [AddCommGroup G] [AddCommGroup H]
variable {r m : ℕ}

/-- The unique preimage in `K` of `r • g` under `i`, using exactness. -/
noncomputable def kOf (S : Setup K G H r m) (g : G) : K :=
  Classical.choose (S.exact (r • g) (by
    rw [map_nsmul, S.r_torsion]))

lemma i_kOf (S : Setup K G H r m) (g : G) :
    S.i (S.kOf g) = r • g :=
  Classical.choose_spec (S.exact (r • g) (by
    rw [map_nsmul, S.r_torsion]))

lemma kOf_unique (S : Setup K G H r m) {g : G} {k : K}
    (hk : S.i k = r • g) : k = S.kOf g := by
  apply S.i_inj
  rw [hk, S.i_kOf]

lemma kOf_add_i (S : Setup K G H r m) (g : G) (k : K) :
    S.kOf (g + S.i k) = S.kOf g + r • k := by
  apply S.i_inj
  calc S.i (S.kOf (g + S.i k)) = r • (g + S.i k) := S.i_kOf _
    _ = r • g + r • S.i k := by rw [nsmul_add]
    _ = S.i (S.kOf g) + S.i (r • k) := by rw [S.i_kOf, map_nsmul]
    _ = S.i (S.kOf g + r • k) := by rw [map_add]

lemma kOf_sub (S : Setup K G H r m) (g h : G) :
    S.kOf (g - h) = S.kOf g - S.kOf h := by
  apply S.i_inj
  calc S.i (S.kOf (g - h)) = r • (g - h) := S.i_kOf _
    _ = r • g - r • h := by rw [nsmul_sub]
    _ = S.i (S.kOf g) - S.i (S.kOf h) := by rw [S.i_kOf, S.i_kOf]
    _ = S.i (S.kOf g - S.kOf h) := by rw [map_sub]

/-- The induced map `x ↦ ψ(r • x)` on a fiber of `π`. -/
noncomputable def fiberMap (S : Setup K G H r m) (Q : H) :
    {x : G // S.pi x = Q} → ZMod m :=
  fun x => S.psi (S.kOf x.val)

lemma fiberMap_add_i (S : Setup K G H r m) (Q : H) (x : G)
    (hx : S.pi x = Q) (k : K) :
    S.fiberMap Q ⟨x + S.i k, by rw [map_add, S.pi_i, add_zero, hx]⟩ =
      S.fiberMap Q ⟨x, hx⟩ + r • S.psi k := by
  unfold fiberMap
  rw [S.kOf_add_i, map_add, map_nsmul]

/-- Multiplication by `r` on `ZMod m` is bijective when `Coprime r m`. -/
lemma nsmul_zmod_bijective (h : Nat.Coprime r m) :
    Function.Bijective (fun z : ZMod m => r • z) := by
  have hu : IsUnit (r : ZMod m) := (ZMod.isUnit_iff_coprime r m).mpr h
  have hbij := IsUnit.isUnit_iff_mulLeft_bijective.mp hu
  simpa [nsmul_eq_mul] using hbij

theorem fiberMap_bijective (S : Setup K G H r m) (Q : H) :
    Function.Bijective (S.fiberMap Q) := by
  classical
  obtain ⟨x0, hx0⟩ := S.pi_surj Q
  have decomp : ∀ x : {x : G // S.pi x = Q}, ∃ k : K,
      x.val = x0 + S.i k := by
    intro x
    have hzero : S.pi (x.val - x0) = 0 := by
      rw [map_sub, x.property, hx0, sub_self]
    rcases S.exact (x.val - x0) hzero with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    exact (add_sub_cancel x0 x.val).symm
  have hF0 : S.fiberMap Q ⟨x0 + S.i 0, by rw [map_add, S.pi_i, add_zero, hx0]⟩ =
      S.fiberMap Q ⟨x0, hx0⟩ := by
    simp
  constructor
  · intro x y hxy
    rcases decomp x with ⟨kx, hx⟩
    rcases decomp y with ⟨ky, hy⟩
    have hxval : x.val = x0 + S.i kx := hx
    have hyval : y.val = x0 + S.i ky := hy
    have hfx : S.fiberMap Q x = S.fiberMap Q ⟨x0, hx0⟩ + r • S.psi kx := by
      have hxsub : x = ⟨x0 + S.i kx, by rw [map_add, S.pi_i, add_zero, hx0]⟩ := by
        apply Subtype.ext
        exact hxval
      rw [hxsub]
      exact S.fiberMap_add_i Q x0 hx0 kx
    have hfy : S.fiberMap Q y = S.fiberMap Q ⟨x0, hx0⟩ + r • S.psi ky := by
      have hysub : y = ⟨x0 + S.i ky, by rw [map_add, S.pi_i, add_zero, hx0]⟩ := by
        apply Subtype.ext
        exact hyval
      rw [hysub]
      exact S.fiberMap_add_i Q x0 hx0 ky
    have hr : r • S.psi kx = r • S.psi ky := by
      have := hxy
      rw [hfx, hfy] at this
      exact add_left_cancel this
    have hpsi : S.psi kx = S.psi ky :=
      (nsmul_zmod_bijective S.coprime).injective hr
    have hk : kx = ky := S.psi.injective hpsi
    apply Subtype.ext
    rw [hxval, hyval, hk]
  · intro t
    let F0 := S.fiberMap Q ⟨x0, hx0⟩
    obtain ⟨z, hz⟩ := (nsmul_zmod_bijective S.coprime).surjective (t - F0)
    dsimp only at hz
    refine ⟨⟨x0 + S.i (S.psi.symm z),
      by rw [map_add, S.pi_i, add_zero, hx0]⟩, ?_⟩
    have hF : S.fiberMap Q ⟨x0 + S.i (S.psi.symm z),
        by rw [map_add, S.pi_i, add_zero, hx0]⟩ =
        S.fiberMap Q ⟨x0, hx0⟩ + r • S.psi (S.psi.symm z) :=
      S.fiberMap_add_i Q x0 hx0 (S.psi.symm z)
    rw [hF]
    have hpsi : S.psi (S.psi.symm z) = z := S.psi.apply_symm_apply z
    rw [hpsi, hz]
    abel

/-- The normalised ratio map `x ↦ ψ(r • x) * u⁻¹` for a fixed unit `u`. -/
noncomputable def ratioMap (S : Setup K G H r m) (Q : H) (u : ZMod m) :
    {x : G // S.pi x = Q} → ZMod m :=
  fun x => S.fiberMap Q x * u⁻¹

theorem ratioMap_bijective (S : Setup K G H r m) (Q : H) {u : ZMod m}
    (hu : IsUnit u) :
    Function.Bijective (S.ratioMap Q u) := by
  have hf := S.fiberMap_bijective Q
  have hright : Function.Bijective (fun z : ZMod m => z * u⁻¹) := by
    refine ⟨?_, ?_⟩
    · intro a b h
      change a * u⁻¹ = b * u⁻¹ at h
      calc a = a * 1 := (mul_one a).symm
        _ = a * (u⁻¹ * u) := by rw [ZMod.inv_mul_of_unit u hu]
        _ = (a * u⁻¹) * u := by ring
        _ = (b * u⁻¹) * u := by rw [h]
        _ = b * (u⁻¹ * u) := by ring
        _ = b * 1 := by rw [ZMod.inv_mul_of_unit u hu]
        _ = b := mul_one b
    · intro t
      refine ⟨t * u, ?_⟩
      calc (t * u) * u⁻¹ = t * (u * u⁻¹) := by ring
        _ = t * 1 := by rw [ZMod.mul_inv_of_unit u hu]
        _ = t := mul_one t
  change Function.Bijective (fun x : {x : G // S.pi x = Q} =>
    S.fiberMap Q x * u⁻¹)
  simpa [Function.comp_def] using hright.comp hf

/-- Anomalous `r = p` contrast: for `m = p^(e-1)` with `e ≥ 2`, any two
points in the same fiber have equal `ψ(p • ·)` values modulo `p`. -/
theorem anomalous_mod_p_invariance {p e : ℕ} (_hp : Nat.Prime p) (he : 2 ≤ e)
    (S : Setup K G H p (p ^ (e - 1)))
    {x1 x2 : G} (hpi : S.pi x1 = S.pi x2) :
    ZMod.castHom (dvd_pow_self p (by omega) : p ∣ p ^ (e - 1)) (ZMod p)
        (S.psi (S.kOf x1)) =
    ZMod.castHom (dvd_pow_self p (by omega) : p ∣ p ^ (e - 1)) (ZMod p)
        (S.psi (S.kOf x2)) := by
  have hzero_pi : S.pi (x1 - x2) = 0 := by
    rw [map_sub, hpi, sub_self]
  rcases S.exact (x1 - x2) hzero_pi with ⟨k, hk⟩
  have hkdiff : S.kOf x1 - S.kOf x2 = p • k := by
    apply S.i_inj
    calc S.i (S.kOf x1 - S.kOf x2) =
        S.i (S.kOf x1) - S.i (S.kOf x2) := by rw [map_sub]
      _ = p • x1 - p • x2 := by rw [S.i_kOf, S.i_kOf]
      _ = p • (x1 - x2) := by rw [nsmul_sub]
      _ = p • S.i k := by rw [← hk]
      _ = S.i (p • k) := by rw [map_nsmul]
  have hpsidiff : S.psi (S.kOf x1) - S.psi (S.kOf x2) = p • S.psi k := by
    rw [← map_sub, hkdiff, map_nsmul]
  let c := ZMod.castHom (dvd_pow_self p (by omega) : p ∣ p ^ (e - 1)) (ZMod p)
  have hdiff_zero : c (S.psi (S.kOf x1)) - c (S.psi (S.kOf x2)) = 0 := by
    rw [← map_sub, hpsidiff]
    rw [nsmul_eq_mul, map_mul]
    have hcp : c (p : ZMod (p ^ (e - 1))) = 0 := by simp [c]
    rw [hcp, zero_mul]
  exact sub_eq_zero.mp hdiff_zero

end Setup

end FiberLift
