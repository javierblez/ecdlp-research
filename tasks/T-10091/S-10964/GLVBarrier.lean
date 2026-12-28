import Mathlib

namespace ECDLP.GLVBarrier

open scoped BigOperators

/-- The Eisenstein norm `u^2 - u*v + v^2` on `ℤ × ℤ`. -/
def eisNorm (v : ℤ × ℤ) : ℤ := v.1 ^ 2 - v.1 * v.2 + v.2 ^ 2

/-- Squared Euclidean norm on `ℤ × ℤ`. -/
def euclidSq (v : ℤ × ℤ) : ℤ := v.1 ^ 2 + v.2 ^ 2

/-- Euclidean dot product on `ℤ × ℤ`. -/
def dot (u v : ℤ × ℤ) : ℤ := u.1 * v.1 + u.2 * v.2

/-- Determinant of two vectors in `ℤ × ℤ`. -/
def det2 (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

/-- The GLV kernel lattice `L_GLV = {(u,v) : r ∣ u + v*λ}`. -/
def inGLV (r lam : ℤ) (v : ℤ × ℤ) : Prop := r ∣ v.1 + v.2 * lam

lemma eisNorm_identity (v : ℤ × ℤ) :
    4 * eisNorm v = (2 * v.1 - v.2) ^ 2 + 3 * v.2 ^ 2 := by
  unfold eisNorm
  ring

lemma eisNorm_nonneg (v : ℤ × ℤ) : 0 ≤ eisNorm v := by
  have h := eisNorm_identity v
  nlinarith [sq_nonneg (2 * v.1 - v.2), sq_nonneg v.2]

lemma eisNorm_eq_zero_iff (v : ℤ × ℤ) : eisNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hid := eisNorm_identity v
    have hA : (2 * v.1 - v.2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * v.1 - v.2), sq_nonneg v.2]
    have hB : v.2 ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * v.1 - v.2), sq_nonneg v.2]
    have hAeq : 2 * v.1 - v.2 = 0 := sq_eq_zero_iff.mp hA
    have hBeq : v.2 = 0 := sq_eq_zero_iff.mp hB
    ext
    · change v.1 = 0
      linarith
    · change v.2 = 0
      exact hBeq
  · intro h
    subst h
    simp [eisNorm]

lemma eisNorm_pos_of_ne_zero {v : ℤ × ℤ} (hv : v ≠ 0) : 0 < eisNorm v := by
  have hle := eisNorm_nonneg v
  have hne : eisNorm v ≠ 0 := by
    intro h
    exact hv ((eisNorm_eq_zero_iff v).mp h)
  omega

lemma euclidSq_nonneg (v : ℤ × ℤ) : 0 ≤ euclidSq v := by
  unfold euclidSq
  nlinarith [sq_nonneg v.1, sq_nonneg v.2]

lemma euclidSq_eq_zero_iff (v : ℤ × ℤ) : euclidSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold euclidSq at h
    have h1 : v.1 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h1' : v.1 = 0 := sq_eq_zero_iff.mp h1
    have h2' : v.2 = 0 := sq_eq_zero_iff.mp h2
    ext <;> assumption
  · intro h
    subst h
    simp [euclidSq]

lemma euclidSq_pos_of_ne_zero {v : ℤ × ℤ} (hv : v ≠ 0) : 0 < euclidSq v := by
  have hle := euclidSq_nonneg v
  have hne : euclidSq v ≠ 0 := by
    intro h
    exact hv ((euclidSq_eq_zero_iff v).mp h)
  omega

lemma euclid_le_two_eisNorm (v : ℤ × ℤ) : euclidSq v ≤ 2 * eisNorm v := by
  unfold euclidSq eisNorm
  nlinarith [sq_nonneg (v.1 - v.2)]

lemma two_eisNorm_le_three_euclid (v : ℤ × ℤ) : 2 * eisNorm v ≤ 3 * euclidSq v := by
  unfold euclidSq eisNorm
  nlinarith [sq_nonneg (v.1 + v.2)]

lemma eisNorm_dvd_of_lattice {r u v lam : ℤ}
    (hlam : r ∣ lam ^ 2 + lam + 1) (hu : r ∣ u + v * lam) :
    r ∣ eisNorm (u, v) := by
  rcases hlam with ⟨k, hk⟩
  rcases hu with ⟨m, hm⟩
  refine ⟨m * (u - v - v * lam) + v ^ 2 * k, ?_⟩
  unfold eisNorm
  calc
    u ^ 2 - u * v + v ^ 2
        = (u + v * lam) * (u - v - v * lam) + v ^ 2 * (lam ^ 2 + lam + 1) := by
          ring
    _ = (r * m) * (u - v - v * lam) + v ^ 2 * (r * k) := by rw [hm, hk]
    _ = r * (m * (u - v - v * lam) + v ^ 2 * k) := by ring

lemma inGLV_add {r lam : ℤ} {v w : ℤ × ℤ}
    (hv : inGLV r lam v) (hw : inGLV r lam w) : inGLV r lam (v + w) := by
  rcases hv with ⟨a, ha⟩
  rcases hw with ⟨b, hb⟩
  refine ⟨a + b, ?_⟩
  simp only [Prod.fst_add, Prod.snd_add]
  calc
    (v.1 + w.1) + (v.2 + w.2) * lam
        = (v.1 + v.2 * lam) + (w.1 + w.2 * lam) := by ring
    _ = r * a + r * b := by rw [ha, hb]
    _ = r * (a + b) := by ring

lemma inGLV_neg {r lam : ℤ} {v : ℤ × ℤ} (hv : inGLV r lam v) :
    inGLV r lam (-v) := by
  rcases hv with ⟨a, ha⟩
  refine ⟨-a, ?_⟩
  simp only [Prod.fst_neg, Prod.snd_neg]
  calc
    (-v.1) + (-v.2) * lam = -(v.1 + v.2 * lam) := by ring
    _ = -(r * a) := by rw [ha]
    _ = r * (-a) := by ring

lemma inGLV_sub {r lam : ℤ} {v w : ℤ × ℤ}
    (hv : inGLV r lam v) (hw : inGLV r lam w) : inGLV r lam (v - w) := by
  simpa [sub_eq_add_neg] using inGLV_add hv (inGLV_neg hw)

lemma glv_base_mem (r lam : ℤ) :
    inGLV r lam (r, 0) ∧ inGLV r lam (-lam, 1) := by
  constructor
  · unfold inGLV
    refine ⟨1, ?_⟩
    ring
  · unfold inGLV
    refine ⟨0, ?_⟩
    ring

lemma glv_base_det (r lam : ℤ) : det2 (r, 0) (-lam, 1) = r := by
  unfold det2
  ring

lemma glv_span (r lam : ℤ) (v : ℤ × ℤ) :
    inGLV r lam v ↔ ∃ a b : ℤ, v = (a * r - b * lam, b) := by
  constructor
  · intro hv
    rcases hv with ⟨m, hm⟩
    refine ⟨m, v.2, ?_⟩
    ext
    · change v.1 = m * r - v.2 * lam
      linarith
    · rfl
  · rintro ⟨a, b, rfl⟩
    unfold inGLV
    refine ⟨a, ?_⟩
    ring

lemma det2_basis_mem {r lam : ℤ} {v w : ℤ × ℤ}
    (hv : inGLV r lam v) (hw : inGLV r lam w) :
    r ∣ det2 v w := by
  rcases (glv_span r lam v).mp hv with ⟨a, b, hv'⟩
  rcases (glv_span r lam w).mp hw with ⟨c, d, hw'⟩
  refine ⟨a * d - b * c, ?_⟩
  rw [hv', hw']
  unfold det2
  ring

lemma gauss_reduced_basis_exists (r lam : ℤ) :
    ∃ b1 b2 : ℤ × ℤ,
      inGLV r lam b1 ∧ inGLV r lam b2 ∧
      det2 b1 b2 = r ∧
      euclidSq b1 ≤ euclidSq b2 ∧
      -euclidSq b1 ≤ 2 * dot b1 b2 ∧
      2 * dot b1 b2 ≤ euclidSq b1 := by
  classical
  have hbase := glv_base_mem r lam
  have hdet0 := glv_base_det r lam
  let P : ℕ → Prop := fun n => ∃ b1 b2 : ℤ × ℤ,
      inGLV r lam b1 ∧ inGLV r lam b2 ∧ det2 b1 b2 = r ∧
      (euclidSq b1).toNat = n
  have hP : ∃ n, P n :=
    ⟨(euclidSq (r, 0)).toNat, (r, 0), (-lam, 1), hbase.1, hbase.2, hdet0, rfl⟩
  let n1 := Nat.find hP
  have hn1spec : P n1 := Nat.find_spec hP
  have hn1min : ∀ m, P m → n1 ≤ m := fun m hm => Nat.find_min' hP hm
  let Q : ℕ → Prop := fun m => ∃ b1 b2 : ℤ × ℤ,
      inGLV r lam b1 ∧ inGLV r lam b2 ∧ det2 b1 b2 = r ∧
      (euclidSq b1).toNat = n1 ∧ (euclidSq b2).toNat = m
  have hQ : ∃ m, Q m := by
    rcases hn1spec with ⟨b1, b2, hb1, hb2, hd, hE1⟩
    exact ⟨(euclidSq b2).toNat, b1, b2, hb1, hb2, hd, hE1, rfl⟩
  let n2 := Nat.find hQ
  have hn2spec : Q n2 := Nat.find_spec hQ
  have hn2min : ∀ m, Q m → n2 ≤ m := fun m hm => Nat.find_min' hQ hm
  rcases hn2spec with ⟨b1, b2, hb1, hb2, hdet, hE1nat, hE2nat⟩
  have hE1nn : 0 ≤ euclidSq b1 := euclidSq_nonneg b1
  have hE2nn : 0 ≤ euclidSq b2 := euclidSq_nonneg b2
  have hE1 : (n1 : ℤ) = euclidSq b1 := by
    rw [← hE1nat]
    exact Int.toNat_of_nonneg hE1nn
  have hE2 : (n2 : ℤ) = euclidSq b2 := by
    rw [← hE2nat]
    exact Int.toNat_of_nonneg hE2nn
  have hle_nat : n1 ≤ n2 := by
    -- exchange the two rows if the second is shorter
    by_contra hnot
    have hlt_nat : n2 < n1 := by omega
    have hlt : euclidSq b2 < euclidSq b1 := by omega
    let b1' : ℤ × ℤ := b2
    let b2' : ℤ × ℤ := -b1
    have hP' : P (euclidSq b1').toNat := ⟨b1', b2', hb2, inGLV_neg hb1, ?_, rfl⟩
    · have hmin := hn1min _ hP'
      have hto : (euclidSq b1').toNat = (euclidSq b2).toNat := rfl
      -- b1' = b2
      have hlt_to : (euclidSq b2).toNat < (euclidSq b1).toNat := by
        rw [hE1nat, hE2nat]
        omega
      omega
    · unfold det2 b1' b2'
      change b2.1 * (-b1.2) - b2.2 * (-b1.1) = r
      have hdd : det2 b1 b2 = r := hdet
      unfold det2 at hdd
      linarith
  have hE1leE2 : euclidSq b1 ≤ euclidSq b2 := by
    omega
  -- dot product reduced condition
  have hdot_upper : 2 * dot b1 b2 ≤ euclidSq b1 := by
    by_contra hnot
    have hgt : euclidSq b1 < 2 * dot b1 b2 := by omega
    let b2' : ℤ × ℤ := b2 - b1
    have hQ' : Q (euclidSq b2').toNat :=
      ⟨b1, b2', hb1, inGLV_sub hb2 hb1, ?_, hE1nat, rfl⟩
    · have hmin := hn2min _ hQ'
      have hto_lt : (euclidSq b2').toNat < (euclidSq b2).toNat := by
        have hlt : euclidSq b2' < euclidSq b2 := by
          unfold dot at hgt
          unfold euclidSq at hgt ⊢
          unfold b2' at ⊢
          simp only [Prod.fst_sub, Prod.snd_sub] at ⊢
          nlinarith
        rw [hE2nat]
        have hnn' : 0 ≤ euclidSq b2' := euclidSq_nonneg b2'
        have hcast : ((euclidSq b2').toNat : ℤ) < euclidSq b2 := by
          rw [Int.toNat_of_nonneg hnn']; exact hlt
        have hcast2 : ((euclidSq b2).toNat : ℤ) = euclidSq b2 :=
          Int.toNat_of_nonneg hE2nn
        omega
      omega
    · unfold b2'
      unfold det2
      simp only [Prod.fst_sub, Prod.snd_sub, dot] at *
      have hdd : det2 b1 b2 = r := hdet
      unfold det2 at hdd
      linarith
  have hdot_lower : -euclidSq b1 ≤ 2 * dot b1 b2 := by
    by_contra hnot
    have hgt : 2 * dot b1 b2 < -euclidSq b1 := by omega
    let b2' : ℤ × ℤ := b2 + b1
    have hQ' : Q (euclidSq b2').toNat :=
      ⟨b1, b2', hb1, inGLV_add hb2 hb1, ?_, hE1nat, rfl⟩
    · have hmin := hn2min _ hQ'
      have hto_lt : (euclidSq b2').toNat < (euclidSq b2).toNat := by
        have hlt : euclidSq b2' < euclidSq b2 := by
          unfold dot at hgt
          unfold euclidSq at hgt ⊢
          unfold b2' at ⊢
          simp only [Prod.fst_add, Prod.snd_add] at ⊢
          nlinarith
        rw [hE2nat]
        have hnn' : 0 ≤ euclidSq b2' := euclidSq_nonneg b2'
        have hcast : ((euclidSq b2').toNat : ℤ) < euclidSq b2 := by
          rw [Int.toNat_of_nonneg hnn']; exact hlt
        have hcast2 : ((euclidSq b2).toNat : ℤ) = euclidSq b2 :=
          Int.toNat_of_nonneg hE2nn
        omega
      omega
    · unfold b2'
      unfold det2
      simp only [Prod.fst_add, Prod.snd_add, dot] at *
      have hdd : det2 b1 b2 = r := hdet
      unfold det2 at hdd
      linarith
  exact ⟨b1, b2, hb1, hb2, hdet, hE1leE2, hdot_lower, hdot_upper⟩

lemma det2_sq_add_dot_sq (u v : ℤ × ℤ) :
    det2 u v ^ 2 + dot u v ^ 2 = euclidSq u * euclidSq v := by
  unfold det2 dot euclidSq
  ring

theorem glv_shortest_eisenstein (r lam : ℤ) (hr : 0 < r)
    (hlam : r ∣ lam ^ 2 + lam + 1) :
    (∀ v : ℤ × ℤ, inGLV r lam v → v ≠ 0 → r ≤ eisNorm v) ∧
    (∃ v : ℤ × ℤ, inGLV r lam v ∧ v ≠ 0 ∧ eisNorm v = r) := by
  have hlower : ∀ v : ℤ × ℤ, inGLV r lam v → v ≠ 0 → r ≤ eisNorm v := by
    intro v hv hvne
    have hQpos := eisNorm_pos_of_ne_zero hvne
    have hQdvd := eisNorm_dvd_of_lattice hlam hv
    rcases hQdvd with ⟨k, hk⟩
    have hkpos : 0 < k := by
      by_contra hnot
      have hk0 : k ≤ 0 := by omega
      have hmul : r * k ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr) hk0
      linarith
    have hk1 : 1 ≤ k := by omega
    have hmul : r * 1 ≤ r * k :=
      mul_le_mul_of_nonneg_left hk1 (le_of_lt hr)
    linarith [hk, hmul]
  refine ⟨hlower, ?_⟩
  obtain ⟨b1, b2, hb1, hb2, hdet, hE12, hdotl, hdotu⟩ :=
    gauss_reduced_basis_exists r lam
  have hb1ne : b1 ≠ 0 := by
    intro h
    rw [h] at hdet
    unfold det2 at hdet
    simp at hdet
    omega
  have hEpos : 0 < euclidSq b1 := euclidSq_pos_of_ne_zero hb1ne
  have hlag := det2_sq_add_dot_sq b1 b2
  rw [hdet] at hlag
  have hEprod : euclidSq b1 ^ 2 ≤ euclidSq b1 * euclidSq b2 := by
    have := mul_le_mul_of_nonneg_left hE12 (le_of_lt hEpos)
    simpa [pow_two] using this
  have hdot_sq : (2 * dot b1 b2) ^ 2 ≤ euclidSq b1 ^ 2 := by
    have h1 : 0 ≤ euclidSq b1 - 2 * dot b1 b2 := by omega
    have h2 : 0 ≤ euclidSq b1 + 2 * dot b1 b2 := by omega
    have h3 : 0 ≤ (euclidSq b1 - 2 * dot b1 b2) *
        (euclidSq b1 + 2 * dot b1 b2) := mul_nonneg h1 h2
    nlinarith
  have h4r2 : 3 * euclidSq b1 ^ 2 ≤ 4 * r ^ 2 := by
    nlinarith [hlag, hEprod, hdot_sq]
  have h3E_lt : 3 * euclidSq b1 < 4 * r := by
    by_contra hnot
    have hle : 4 * r ≤ 3 * euclidSq b1 := by omega
    have h4r_nn : 0 ≤ 4 * r := by linarith [hr]
    have h3E_nn : 0 ≤ 3 * euclidSq b1 := by linarith [le_of_lt hEpos]
    have hsq : (4 * r) ^ 2 ≤ (3 * euclidSq b1) ^ 2 := by
      have hsub : 0 ≤ 3 * euclidSq b1 - 4 * r := sub_nonneg.mpr hle
      have hsum : 0 ≤ 3 * euclidSq b1 + 4 * r := by linarith
      have hmul := mul_nonneg hsub hsum
      nlinarith
    have hE2pos : 0 < euclidSq b1 ^ 2 := by nlinarith [sq_pos_of_pos hEpos]
    nlinarith [h4r2, hsq, hE2pos]
  have hQpos := eisNorm_pos_of_ne_zero hb1ne
  have hQdvd := eisNorm_dvd_of_lattice hlam hb1
  have hQlt : eisNorm b1 < 2 * r := by
    have h2Q := two_eisNorm_le_three_euclid b1
    linarith
  rcases hQdvd with ⟨k, hk⟩
  have hkpos : 0 < k := by
    by_contra hnot
    have hk0 : k ≤ 0 := by omega
    have hmul : r * k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr) hk0
    linarith
  have hklt : k < 2 := by
    by_contra hnot
    have hkge : 2 ≤ k := by omega
    have hmul : r * 2 ≤ r * k :=
      mul_le_mul_of_nonneg_left hkge (le_of_lt hr)
    linarith
  have hk1 : k = 1 := by omega
  refine ⟨b1, hb1, hb1ne, ?_⟩
  rw [hk, hk1]
  ring

/-- Squared Euclidean first successive minimum of `L_GLV`, as a real infimum. -/
noncomputable def lambda1Sq (r lam : ℤ) : ℝ :=
  sInf {x : ℝ | ∃ v : ℤ × ℤ, inGLV r lam v ∧ v ≠ 0 ∧ x = (euclidSq v : ℝ)}

/-- Euclidean first successive minimum of `L_GLV`. -/
noncomputable def lambda1 (r lam : ℤ) : ℝ := Real.sqrt (lambda1Sq r lam)

lemma glv_lambda1_bounds (r lam : ℤ) (hr : 0 < r)
    (hlam : r ∣ lam ^ 2 + lam + 1) :
    Real.sqrt (2 * (r : ℝ) / 3) ≤ lambda1 r lam ∧
      lambda1 r lam ≤ Real.sqrt (2 * (r : ℝ)) := by
  let S : Set ℝ := {x : ℝ | ∃ v : ℤ × ℤ, inGLV r lam v ∧ v ≠ 0 ∧
    x = (euclidSq v : ℝ)}
  have hmem_base : ((euclidSq (r, 0) : ℤ) : ℝ) ∈ S := by
    refine ⟨(r, 0), ?_, ?_, rfl⟩
    · unfold inGLV
      refine ⟨1, ?_⟩
      ring
    · intro h
      have hr0 : r = 0 := by
        have := congrArg Prod.fst h
        simpa using this
      omega
  have hne : S.Nonempty := ⟨_, hmem_base⟩
  have hshort := glv_shortest_eisenstein r lam hr hlam
  have hlower : ∀ x ∈ S, 2 * (r : ℝ) / 3 ≤ x := by
    rintro x ⟨v, hv, hvne, rfl⟩
    have hQ : r ≤ eisNorm v := hshort.1 v hv hvne
    have h2Q := two_eisNorm_le_three_euclid v
    have hint : 2 * r ≤ 3 * euclidSq v := by linarith
    have hreal : 2 * (r : ℝ) ≤ 3 * (euclidSq v : ℝ) := by
      exact_mod_cast hint
    linarith
  have hbdd : BddBelow S := ⟨2 * (r : ℝ) / 3, hlower⟩
  have hsInf_lower : 2 * (r : ℝ) / 3 ≤ lambda1Sq r lam :=
    le_csInf hne hlower
  obtain ⟨b1, hb1, hb1ne, hQb1⟩ := hshort.2
  have hEb1_le : (euclidSq b1 : ℝ) ≤ 2 * (r : ℝ) := by
    have hle : euclidSq b1 ≤ 2 * eisNorm b1 := euclid_le_two_eisNorm b1
    have hint : euclidSq b1 ≤ 2 * r := by linarith
    exact_mod_cast hint
  have hmem_b1 : ((euclidSq b1 : ℤ) : ℝ) ∈ S := ⟨b1, hb1, hb1ne, rfl⟩
  have hsInf_upper : lambda1Sq r lam ≤ (euclidSq b1 : ℝ) :=
    csInf_le hbdd hmem_b1
  have hsInf_le : lambda1Sq r lam ≤ 2 * (r : ℝ) := by linarith
  constructor
  · unfold lambda1
    apply Real.sqrt_le_sqrt
    linarith
  · unfold lambda1
    apply Real.sqrt_le_sqrt
    linarith

lemma decomposition_box_area_lower (r : ℕ) (hr : 0 < r) (lam : ℤ) (B : ℕ)
    (hcover : ∀ k : ZMod r, ∃ a b : ℤ,
      -(B : ℤ) ≤ a ∧ a ≤ (B : ℤ) ∧
      -(B : ℤ) ≤ b ∧ b ≤ (B : ℤ) ∧
      k = ((a + b * lam : ℤ) : ZMod r)) :
    r ≤ (2 * B + 1) ^ 2 := by
  classical
  have : NeZero r := ⟨by omega⟩
  let A : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let S : Finset (ℤ × ℤ) := A.product A
  let f : ℤ × ℤ → ZMod r := fun p => ((p.1 + p.2 * lam : ℤ) : ZMod r)
  have hcardA : A.card = 2 * B + 1 := by
    simp [A]
    omega
  have hcardS : S.card = (2 * B + 1) ^ 2 := by
    simp [S, hcardA, pow_two]
  have hsub : (Finset.univ : Finset (ZMod r)) ⊆ S.image f := by
    intro k hk
    rcases hcover k with ⟨a, b, ha1, ha2, hb1, hb2, hkab⟩
    have ha : a ∈ A := by
      simp only [A, Finset.mem_Icc]
      exact ⟨ha1, ha2⟩
    have hb : b ∈ A := by
      simp only [A, Finset.mem_Icc]
      exact ⟨hb1, hb2⟩
    refine Finset.mem_image.mpr ⟨(a, b), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨ha, hb⟩
    · simp only [f]
      exact hkab.symm
  have hcard_univ : (Finset.univ : Finset (ZMod r)).card = r := by
    rw [Finset.card_univ, ZMod.card]
  calc
    r = (Finset.univ : Finset (ZMod r)).card := hcard_univ.symm
    _ ≤ (S.image f).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = (2 * B + 1) ^ 2 := hcardS

lemma decomposition_box_radius_lower (r : ℕ) (hr : 0 < r) (lam : ℤ) (B : ℕ)
    (hcover : ∀ k : ZMod r, ∃ a b : ℤ,
      -(B : ℤ) ≤ a ∧ a ≤ (B : ℤ) ∧
      -(B : ℤ) ≤ b ∧ b ≤ (B : ℤ) ∧
      k = ((a + b * lam : ℤ) : ZMod r)) :
    (Real.sqrt (r : ℝ) - 1) / 2 ≤ (B : ℝ) := by
  have harea := decomposition_box_area_lower r hr lam B hcover
  have hcast : (r : ℝ) ≤ ((2 * B + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast harea
  have hnonneg : 0 ≤ 2 * (B : ℝ) + 1 := by positivity
  have hsqrt : Real.sqrt (r : ℝ) ≤ 2 * (B : ℝ) + 1 := by
    rw [← Real.sqrt_sq hnonneg]
    apply Real.sqrt_le_sqrt
    simpa [Nat.cast_add, Nat.cast_mul] using hcast
  linarith

lemma exists_uncovered_scalar_of_box_area_lt (r : ℕ) (hr : 0 < r) (lam : ℤ) (B : ℕ)
    (harea : (2 * B + 1) ^ 2 < r) :
    ∃ k : ZMod r, ∀ a b : ℤ,
      -(B : ℤ) ≤ a → a ≤ (B : ℤ) →
      -(B : ℤ) ≤ b → b ≤ (B : ℤ) →
      k ≠ ((a + b * lam : ℤ) : ZMod r) := by
  by_contra hnot
  push Not at hnot
  apply (Nat.not_le.mpr harea)
  apply decomposition_box_area_lower r hr lam B
  intro k
  rcases hnot k with ⟨a, b, ha1, ha2, hb1, hb2, hkab⟩
  exact ⟨a, b, ha1, ha2, hb1, hb2, hkab⟩

/-- Fixed-step table search: if every target in `ZMod r` is a sum of an element
of a table `A` and one of at most `|B|` steps, then `r ≤ |A| * |B|`. -/
theorem table_search_cover_product (r : ℕ) (hr : 0 < r)
    (A B : Finset (ZMod r))
    (hcover : ∀ k : ZMod r, ∃ a ∈ A, ∃ b ∈ B, k = a + b) :
    r ≤ A.card * B.card := by
  classical
  have : NeZero r := ⟨by omega⟩
  let P : Finset (ZMod r × ZMod r) := A.product B
  let f : ZMod r × ZMod r → ZMod r := fun p => p.1 + p.2
  have hsub : (Finset.univ : Finset (ZMod r)) ⊆ P.image f := by
    intro k hk
    rcases hcover k with ⟨a, ha, b, hb, hkab⟩
    refine Finset.mem_image.mpr ⟨(a, b), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨ha, hb⟩
    · simp only [f]
      exact hkab.symm
  have hcardP : P.card = A.card * B.card := by
    simp [P]
  have hcard_univ : (Finset.univ : Finset (ZMod r)).card = r := by
    rw [Finset.card_univ, ZMod.card]
  calc
    r = (Finset.univ : Finset (ZMod r)).card := hcard_univ.symm
    _ ≤ (P.image f).card := Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le
    _ = A.card * B.card := hcardP

theorem table_search_time_space_product (r : ℕ) (hr : 0 < r)
    (A B : Finset (ZMod r))
    (hcover : ∀ k : ZMod r, ∃ a ∈ A, ∃ b ∈ B, k = a + b) :
    (r : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
  have h := table_search_cover_product r hr A B hcover
  exact_mod_cast h

theorem table_search_time_lower_of_space (r : ℕ) (hr : 0 < r)
    (A B : Finset (ZMod r))
    (hcover : ∀ k : ZMod r, ∃ a ∈ A, ∃ b ∈ B, k = a + b)
    {m : ℕ} (hm : 0 < m) (hA : A.card ≤ m) :
    (r : ℝ) / (m : ℝ) ≤ (B.card : ℝ) := by
  have hprod := table_search_time_space_product r hr A B hcover
  have hAle : (A.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hA
  have hBnn : 0 ≤ (B.card : ℝ) := by positivity
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmul : (A.card : ℝ) * (B.card : ℝ) ≤ (m : ℝ) * (B.card : ℝ) :=
    mul_le_mul_of_nonneg_right hAle hBnn
  have hbound : (r : ℝ) ≤ (m : ℝ) * (B.card : ℝ) := le_trans hprod hmul
  rw [div_le_iff₀ hmpos]
  simpa [mul_comm] using hbound

theorem table_search_time_plus_space_lower (r : ℕ) (hr : 0 < r)
    (A B : Finset (ZMod r))
    (hcover : ∀ k : ZMod r, ∃ a ∈ A, ∃ b ∈ B, k = a + b) :
    2 * Real.sqrt (r : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
  have hprod : (r : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) :=
    table_search_time_space_product r hr A B hcover
  have hAn : 0 ≤ (A.card : ℝ) := by positivity
  have hBn : 0 ≤ (B.card : ℝ) := by positivity
  have hsqrt_prod : Real.sqrt (r : ℝ) ≤
      Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) :=
    Real.sqrt_le_sqrt hprod
  have hamgm : Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) ≤
      ((A.card : ℝ) + (B.card : ℝ)) / 2 := by
    have hle : (A.card : ℝ) * (B.card : ℝ) ≤
        (((A.card : ℝ) + (B.card : ℝ)) / 2) ^ 2 := by
      nlinarith [sq_nonneg ((A.card : ℝ) - (B.card : ℝ))]
    have hsqrtle := Real.sqrt_le_sqrt hle
    have hsq : Real.sqrt ((((A.card : ℝ) + (B.card : ℝ)) / 2) ^ 2) =
        ((A.card : ℝ) + (B.card : ℝ)) / 2 :=
      Real.sqrt_sq (by positivity)
    linarith
  linarith

theorem table_search_time_ge_sqrt_of_space_le_sqrt (r : ℕ) (hr : 0 < r)
    (A B : Finset (ZMod r))
    (hcover : ∀ k : ZMod r, ∃ a ∈ A, ∃ b ∈ B, k = a + b)
    (hA : (A.card : ℝ) ≤ Real.sqrt (r : ℝ)) :
    Real.sqrt (r : ℝ) ≤ (B.card : ℝ) := by
  have hprod := table_search_time_space_product r hr A B hcover
  have hAn : 0 ≤ (A.card : ℝ) := by positivity
  have hBn : 0 ≤ (B.card : ℝ) := by positivity
  have hmul : (A.card : ℝ) * (B.card : ℝ) ≤
      Real.sqrt (r : ℝ) * (B.card : ℝ) :=
    mul_le_mul_of_nonneg_right hA hBn
  have hle : (r : ℝ) ≤ Real.sqrt (r : ℝ) * (B.card : ℝ) :=
    le_trans hprod hmul
  have hsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hle' : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) ≤
      Real.sqrt (r : ℝ) * (B.card : ℝ) := by
    rw [hsq]
    exact hle
  have hsqrt_pos : 0 < Real.sqrt (r : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hr)
  exact le_of_mul_le_mul_left hle' hsqrt_pos

/-- The standard baby-step giant-step cover: two tables of size at most
`floor(sqrt r) + 1` cover all of `ZMod r` by pairwise sums. -/
theorem bsgs_cover_exists (r : ℕ) (hr : 0 < r) :
    ∃ A B : Finset (ZMod r),
      (∀ k : ZMod r, ∃ a ∈ A, ∃ b ∈ B, k = a + b) ∧
      A.card ≤ Nat.sqrt r + 1 ∧ B.card ≤ Nat.sqrt r + 1 := by
  classical
  have : NeZero r := ⟨by omega⟩
  let m : ℕ := Nat.sqrt r + 1
  have hmpos : 0 < m := Nat.succ_pos _
  have hlt : r < m * m := Nat.lt_succ_sqrt r
  let A : Finset (ZMod r) := (Finset.range m).image (fun t : ℕ => (t : ZMod r))
  let B : Finset (ZMod r) :=
    (Finset.range m).image (fun q : ℕ => ((q * m : ℕ) : ZMod r))
  have hA : A.card ≤ m := by
    calc
      A.card ≤ (Finset.range m).card := Finset.card_image_le
      _ = m := Finset.card_range m
  have hB : B.card ≤ m := by
    calc
      B.card ≤ (Finset.range m).card := Finset.card_image_le
      _ = m := Finset.card_range m
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro k
    let v : ℕ := k.val
    have hv : v < r := ZMod.val_lt k
    have hvlt : v < m * m := lt_trans hv hlt
    let q : ℕ := v / m
    let t : ℕ := v % m
    have hq : q < m := (Nat.div_lt_iff_lt_mul hmpos).mpr hvlt
    have ht : t < m := Nat.mod_lt v hmpos
    refine ⟨(t : ZMod r), ?_, ((q * m : ℕ) : ZMod r), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩
    · exact Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hq, rfl⟩
    · have hv_eq : m * q + t = v := Nat.div_add_mod v m
      have hvz : (v : ZMod r) = k := ZMod.natCast_zmod_val k
      calc
        k = (v : ZMod r) := hvz.symm
        _ = ((m * q + t : ℕ) : ZMod r) := by rw [hv_eq]
        _ = ((t : ZMod r) + ((q * m : ℕ) : ZMod r)) := by
              push_cast
              ring
  · simpa [m] using hA
  · simpa [m] using hB

end ECDLP.GLVBarrier
