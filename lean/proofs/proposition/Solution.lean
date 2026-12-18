import Mathlib
import Target

abbrev r36 := QuadraticAlgebra ℤ (-3) 1

def box36 : Finset r36 :=
  ((Finset.Icc (-20 : ℤ) 20) ×ˢ (Finset.Icc (-20 : ℤ) 20)).image fun p => ⟨p.1, p.2⟩

def sec36 (u : r36) : Prop := 0 < u.im ∨ (u.im = 0 ∧ 0 < u.re)

instance (u : r36) : Decidable (sec36 u) := by unfold sec36; infer_instance

def dvR36 (u z : r36) : Prop :=
  QuadraticAlgebra.norm u ∣ (star u * z).re ∧ QuadraticAlgebra.norm u ∣ (star u * z).im

instance (u z : r36) : Decidable (dvR36 u z) := by unfold dvR36; infer_instance

lemma nrm36 (z : r36) :
    QuadraticAlgebra.norm z = z.re * z.re + z.re * z.im + 3 * z.im * z.im := by
  rw [QuadraticAlgebra.norm_def]; ring

lemma nrm36_nonneg (z : r36) : 0 ≤ QuadraticAlgebra.norm z := by
  rw [nrm36]; nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

lemma nrm36_zero {z : r36} (h : QuadraticAlgebra.norm z = 0) : z = 0 := by
  rw [nrm36] at h
  have h1 : (2 * z.re + z.im) ^ 2 + 11 * z.im ^ 2 = 0 := by linarith
  have h2 : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
  have h3 : z.re = 0 := by
    rw [h2] at h1
    nlinarith [sq_nonneg z.re]
  exact QuadraticAlgebra.ext h3 h2

lemma star_mul_self36 (u : r36) :
    star u * u = ((QuadraticAlgebra.norm u : ℤ) : r36) := by
  rw [mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  rfl

lemma intmul_re36 (k : ℤ) (w : r36) : (((k : ℤ) : r36) * w).re = k * w.re := by simp

lemma intmul_im36 (k : ℤ) (w : r36) : (((k : ℤ) : r36) * w).im = k * w.im := by simp

lemma dvd_iff36 {u z : r36} (hu : u ≠ 0) : u ∣ z ↔ dvR36 u z := by
  have hn0 : QuadraticAlgebra.norm u ≠ 0 := fun h => hu (nrm36_zero h)
  constructor
  · rintro ⟨w, rfl⟩
    have e : star u * (u * w) = ((QuadraticAlgebra.norm u : ℤ) : r36) * w := by
      rw [← mul_assoc, star_mul_self36]
    unfold dvR36
    rw [e]
    constructor
    · exact ⟨w.re, intmul_re36 _ _⟩
    · exact ⟨w.im, intmul_im36 _ _⟩
  · rintro ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩
    refine ⟨⟨c1, c2⟩, ?_⟩
    have e : star u * z = ((QuadraticAlgebra.norm u : ℤ) : r36) * ⟨c1, c2⟩ := by
      apply QuadraticAlgebra.ext
      · rw [intmul_re36]; exact h1
      · rw [intmul_im36]; exact h2
    have e2 : ((QuadraticAlgebra.norm u : ℤ) : r36) * z =
        ((QuadraticAlgebra.norm u : ℤ) : r36) * (u * ⟨c1, c2⟩) := by
      calc ((QuadraticAlgebra.norm u : ℤ) : r36) * z = u * (star u * z) := by
            rw [← mul_assoc, mul_comm u (star u), star_mul_self36]
        _ = u * (((QuadraticAlgebra.norm u : ℤ) : r36) * ⟨c1, c2⟩) := by rw [e]
        _ = ((QuadraticAlgebra.norm u : ℤ) : r36) * (u * ⟨c1, c2⟩) := by ring
    have hre := congrArg QuadraticAlgebra.re e2
    have him := congrArg QuadraticAlgebra.im e2
    rw [intmul_re36, intmul_re36] at hre
    rw [intmul_im36, intmul_im36] at him
    exact QuadraticAlgebra.ext (mul_left_cancel₀ hn0 hre) (mul_left_cancel₀ hn0 him)

lemma zero_not_sec36 : ¬ sec36 (0 : r36) := by
  simp [sec36]

lemma big36 {u : r36} (h : 7 < u.im ∨ u.im < -7) : 135 < QuadraticAlgebra.norm u := by
  rw [nrm36]
  rcases h with h | h
  · nlinarith [sq_nonneg (2 * u.re + u.im), mul_nonneg (show (0:ℤ) ≤ u.im - 8 by linarith)
      (show (0:ℤ) ≤ u.im + 8 by linarith)]
  · nlinarith [sq_nonneg (2 * u.re + u.im), mul_nonneg (show (0:ℤ) ≤ -u.im - 8 by linarith)
      (show (0:ℤ) ≤ -u.im + 8 by linarith)]

lemma bounds36 {u : r36} (hN : QuadraticAlgebra.norm u ≤ 135) : u ∈ box36 := by
  rw [nrm36] at hN
  have hy1 : -20 ≤ u.im := by nlinarith [sq_nonneg (2 * u.re + u.im), sq_nonneg (u.im + 7)]
  have hy2 : u.im ≤ 20 := by nlinarith [sq_nonneg (2 * u.re + u.im), sq_nonneg (u.im - 7)]
  have hx1 : -20 ≤ u.re := by
    nlinarith [sq_nonneg (u.re + 20), sq_nonneg u.im, sq_nonneg (u.re + u.im)]
  have hx2 : u.re ≤ 20 := by
    nlinarith [sq_nonneg (u.re - 20), sq_nonneg u.im, sq_nonneg (u.re + u.im)]
  unfold box36
  rw [Finset.mem_image]
  exact ⟨(u.re, u.im), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨hx1, hx2⟩, Finset.mem_Icc.mpr ⟨hy1, hy2⟩⟩, rfl⟩

lemma mem_box_dvd36 {u z : r36} (hz : z ≠ 0) (hNz : QuadraticAlgebra.norm z ≤ 135)
    (hd : u ∣ z) (hs : sec36 u) : u ∈ box36 := by
  have hu : u ≠ 0 := fun h => zero_not_sec36 (h ▸ hs)
  have hnz : QuadraticAlgebra.norm z ≠ 0 := fun h => hz (nrm36_zero h)
  have hdvd : QuadraticAlgebra.norm u ∣ QuadraticAlgebra.norm z := map_dvd QuadraticAlgebra.norm hd
  have hle : QuadraticAlgebra.norm u ≤ QuadraticAlgebra.norm z :=
    Int.le_of_dvd (lt_of_le_of_ne (nrm36_nonneg z) (Ne.symm hnz)) hdvd
  exact bounds36 (le_trans hle hNz)

lemma prime36 : Prime (⟨0, 1⟩ : r36) := by
  have key : ∀ w : r36, (⟨0, 1⟩ : r36) ∣ w ↔ (3 : ℤ) ∣ w.re := by
    intro w
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨-v.im, ?_⟩
      simp only [QuadraticAlgebra.re_mul]
      ring
    · rintro ⟨k, hk⟩
      refine ⟨⟨w.im + k, -k⟩, ?_⟩
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul]
        simp
        linarith
      · simp only [QuadraticAlgebra.im_mul]
        simp
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg QuadraticAlgebra.im h
    simp at this
  · intro h
    have h2 := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp h
    rw [nrm36] at h2
    simp at h2
    rcases Int.isUnit_iff.mp h2 with h3 | h3 <;> norm_num at h3
  · intro a b hab
    rw [key] at hab
    have hre : (a * b).re = a.re * b.re - 3 * a.im * b.im := by
      simp only [QuadraticAlgebra.re_mul]; ring
    rw [hre] at hab
    have h3 : (3 : ℤ) ∣ a.re * b.re := by
      have h4 : (3 : ℤ) ∣ 3 * a.im * b.im := ⟨a.im * b.im, by ring⟩
      have h5 := dvd_add hab h4
      simpa using h5
    have hp : Prime (3 : ℤ) := by norm_num
    rcases hp.dvd_mul.mp h3 with h | h
    · exact Or.inl ((key a).mpr h)
    · exact Or.inr ((key b).mpr h)

lemma sqrt_sq36 (u : r36) :
    Real.sqrt ((QuadraticAlgebra.norm u : ℤ) : ℝ) ^ 2 = ((QuadraticAlgebra.norm u : ℤ) : ℝ) :=
  Real.sq_sqrt (by exact_mod_cast nrm36_nonneg u)

lemma dsum36 (n : ℕ) (z : r36) (hz : z ≠ 0) (hNz : QuadraticAlgebra.norm z ≤ 135) :
    (∑ᶠ u : r36, @ite ℝ (u ∣ z ∧ (u ∈ {z : r36 | if (-11 : ℤ) = -1 ∨ (-11 : ℤ) = -3 then
        0 < z.re ∧ 0 ≤ z.im else 0 < z.im ∨ (z.im = 0 ∧ 0 < z.re)})) (Classical.propDecidable _)
        (Real.sqrt ((QuadraticAlgebra.norm u : ℤ) : ℝ) ^ n) 0) =
      ∑ u ∈ box36, if dvR36 u z ∧ sec36 u then
        Real.sqrt ((QuadraticAlgebra.norm u : ℤ) : ℝ) ^ n else 0 := by
  have hc : ∀ u : r36, (u ∣ z ∧ (u ∈ {z : r36 | if (-11 : ℤ) = -1 ∨ (-11 : ℤ) = -3 then
        0 < z.re ∧ 0 ≤ z.im else 0 < z.im ∨ (z.im = 0 ∧ 0 < z.re)})) ↔
        (u ∣ z ∧ sec36 u) := by
    intro u
    simp [sec36]
  rw [finsum_eq_finsetSum_of_support_subset]
  · apply Finset.sum_congr rfl
    intro u hu
    by_cases h1 : u ∣ z ∧ sec36 u
    · have hu0 : u ≠ 0 := fun h => zero_not_sec36 (h ▸ h1.2)
      rw [@ite_eq_left _ (Classical.propDecidable _) ((hc u).mpr h1),
        ite_eq_left ⟨(dvd_iff36 hu0).mp h1.1, h1.2⟩]
    · rw [@ite_eq_right _ (Classical.propDecidable _) (fun h => h1 ((hc u).mp h))]
      rw [ite_eq_right]
      rintro ⟨hd, hs⟩
      have hu0 : u ≠ 0 := fun h => zero_not_sec36 (h ▸ hs)
      exact h1 ⟨(dvd_iff36 hu0).mpr hd, hs⟩
  · intro u hu
    rw [Function.mem_support] at hu
    by_cases h1 : u ∣ z ∧ (u ∈ {z : r36 | if (-11 : ℤ) = -1 ∨ (-11 : ℤ) = -3 then
        0 < z.re ∧ 0 ≤ z.im else 0 < z.im ∨ (z.im = 0 ∧ 0 < z.re)})
    · have h2 := (hc u).mp h1
      exact Finset.mem_coe.mpr (mem_box_dvd36 hz hNz h2.1 h2.2)
    · rw [@ite_eq_right _ (Classical.propDecidable _) h1] at hu
      exact absurd rfl hu


lemma box_coord36 {u : r36} (hu : u ∈ box36) :
    -20 ≤ u.re ∧ u.re ≤ 20 ∧ -20 ≤ u.im ∧ u.im ≤ 20 := by
  unfold box36 at hu
  rw [Finset.mem_image] at hu
  obtain ⟨p, hp, rfl⟩ := hu
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
  exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩

lemma nrm_dvd36 {u z : r36} (hz : z ≠ 0) (hNz : QuadraticAlgebra.norm z ≤ 135)
    (hd : dvR36 u z) (hs : sec36 u) : -7 ≤ u.im ∧ u.im ≤ 7 := by
  have hu : u ≠ 0 := fun h => zero_not_sec36 (h ▸ hs)
  have hdz : u ∣ z := (dvd_iff36 hu).mpr hd
  have hnz : QuadraticAlgebra.norm z ≠ 0 := fun h => hz (nrm36_zero h)
  have hdvd : QuadraticAlgebra.norm u ∣ QuadraticAlgebra.norm z := map_dvd QuadraticAlgebra.norm hdz
  have hle : QuadraticAlgebra.norm u ≤ QuadraticAlgebra.norm z :=
    Int.le_of_dvd (lt_of_le_of_ne (nrm36_nonneg z) (Ne.symm hnz)) hdvd
  have h135 : QuadraticAlgebra.norm u ≤ 135 := le_trans hle hNz
  constructor
  · by_contra hc
    push Not at hc
    have := big36 (u := u) (Or.inr hc)
    linarith
  · by_contra hc
    push Not at hc
    have := big36 (u := u) (Or.inl hc)
    linarith

lemma cls_x : ∀ u ∈ box36, (dvR36 u 3 ∧ sec36 u) ↔ u ∈ ({⟨1, 0⟩, ⟨3, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩} : Finset r36) := by
  intro u hu
  obtain ⟨h1, h2, h3, h4⟩ := box_coord36 hu
  have key : ∀ x ∈ Finset.Icc (-20 : ℤ) 20, ∀ y ∈ Finset.Icc (-20 : ℤ) 20,
      (dvR36 (⟨x, y⟩ : r36) 3 ∧ sec36 ⟨x, y⟩) ↔ (⟨x, y⟩ : r36) ∈ ({⟨1, 0⟩, ⟨3, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩} : Finset r36) := by decide
  have := key u.re (Finset.mem_Icc.mpr ⟨h1, h2⟩) u.im (Finset.mem_Icc.mpr ⟨h3, h4⟩)
  simpa using this

lemma cls_z : ∀ u ∈ box36, (dvR36 u ⟨-3, 7⟩ ∧ sec36 u) ↔ u ∈ ({⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨-3, 1⟩, ⟨-3, 2⟩, ⟨3, 2⟩, ⟨6, 1⟩, ⟨-3, 7⟩} : Finset r36) := by
  intro u hu
  obtain ⟨h1, h2, h3, h4⟩ := box_coord36 hu
  have key : ∀ x ∈ Finset.Icc (-20 : ℤ) 20, ∀ y ∈ Finset.Icc (-20 : ℤ) 20,
      (dvR36 (⟨x, y⟩ : r36) ⟨-3, 7⟩ ∧ sec36 ⟨x, y⟩) ↔ (⟨x, y⟩ : r36) ∈ ({⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨-3, 1⟩, ⟨-3, 2⟩, ⟨3, 2⟩, ⟨6, 1⟩, ⟨-3, 7⟩} : Finset r36) := by decide
  have := key u.re (Finset.mem_Icc.mpr ⟨h1, h2⟩) u.im (Finset.mem_Icc.mpr ⟨h3, h4⟩)
  simpa using this

lemma sum_x : (∑ u ∈ box36, if dvR36 u 3 ∧ sec36 u then
    Real.sqrt ((QuadraticAlgebra.norm u : ℤ) : ℝ) ^ 2 else 0) = 16 := by
  have hsub : ({⟨1, 0⟩, ⟨3, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩} : Finset r36) ⊆ box36 := by
    intro u hu
    apply bounds36
    fin_cases hu <;> norm_num [nrm36, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  rw [← Finset.sum_subset hsub (fun u hu hnu => ite_eq_right (fun h => hnu ((cls_x u hu).mp h)))]
  rw [Finset.sum_congr rfl (fun u hu => by
    rw [ite_eq_left ((cls_x u (hsub hu)).mpr hu), sqrt_sq36])]
  simp only [nrm36]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  norm_num

lemma sum_z : (∑ u ∈ box36, if dvR36 u ⟨-3, 7⟩ ∧ sec36 u then
    Real.sqrt ((QuadraticAlgebra.norm u : ℤ) : ℝ) ^ 2 else 0) = 240 := by
  have hsub : ({⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨-3, 1⟩, ⟨-3, 2⟩, ⟨3, 2⟩, ⟨6, 1⟩, ⟨-3, 7⟩} : Finset r36) ⊆ box36 := by
    intro u hu
    apply bounds36
    fin_cases hu <;> norm_num [nrm36, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  rw [← Finset.sum_subset hsub (fun u hu hnu => ite_eq_right (fun h => hnu ((cls_z u hu).mp h)))]
  rw [Finset.sum_congr rfl (fun u hu => by
    rw [ite_eq_left ((cls_z u (hsub hu)).mpr hu), sqrt_sq36])]
  simp only [nrm36]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  norm_num

lemma xval36 : (⟨0, 1⟩ : r36) ^ 1 * star (⟨0, 1⟩ : r36) ^ 1 = 3 := by
  apply QuadraticAlgebra.ext <;> simp

lemma nrm_x36 : QuadraticAlgebra.norm ((⟨0, 1⟩ : r36) ^ 1 * star (⟨0, 1⟩ : r36) ^ 1) = 9 := by
  rw [xval36, nrm36]; norm_num [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

lemma nrm_z36 : QuadraticAlgebra.norm (⟨-3, 7⟩ : r36) = 135 := by norm_num [nrm36]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hd : (-11 : ℤ) ∈ ({-163, -67, -43, -19, -11, -7, -3, -2, -1} : Finset ℤ) := by decide
  have H := h (-11) hd
  simp only [] at H
  have H2 := H ⟨0, 1⟩ prime36 1 1 2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, H3⟩ := H2
  have hz0 : (⟨-3, 7⟩ : r36) ≠ 0 := by
    intro h0
    have := congrArg QuadraticAlgebra.im h0
    simp at this
  have hx0 : (⟨0, 1⟩ : r36) ^ 1 * star (⟨0, 1⟩ : r36) ^ 1 ≠ 0 := by
    rw [xval36]; norm_num
  have hidx :
      (∑ᶠ (u : r36), @ite ℝ (u ∣ (⟨0, 1⟩ : r36) ^ 1 * star (⟨0, 1⟩ : r36) ^ 1 ∧
          (u ∈ {z : r36 | if (-11 : ℤ) = -1 ∨ (-11 : ℤ) = -3 then
            0 < z.re ∧ 0 ≤ z.im else 0 < z.im ∨ (z.im = 0 ∧ 0 < z.re)})) (Classical.propDecidable _)
          (Real.sqrt ((QuadraticAlgebra.norm u : ℤ) : ℝ) ^ ((2 : ℕ) : ℤ)) 0) /
        Real.sqrt ((QuadraticAlgebra.norm ((⟨0, 1⟩ : r36) ^ 1 * star (⟨0, 1⟩ : r36) ^ 1) : ℤ) : ℝ) ^ 2 =
      (∑ᶠ (u : r36), @ite ℝ (u ∣ (⟨-3, 7⟩ : r36) ∧
          (u ∈ {z : r36 | if (-11 : ℤ) = -1 ∨ (-11 : ℤ) = -3 then
            0 < z.re ∧ 0 ≤ z.im else 0 < z.im ∨ (z.im = 0 ∧ 0 < z.re)})) (Classical.propDecidable _)
          (Real.sqrt ((QuadraticAlgebra.norm u : ℤ) : ℝ) ^ ((2 : ℕ) : ℤ)) 0) /
        Real.sqrt ((QuadraticAlgebra.norm (⟨-3, 7⟩ : r36) : ℤ) : ℝ) ^ 2 := by
    have dx := dsum36 2 ((⟨0, 1⟩ : r36) ^ 1 * star (⟨0, 1⟩ : r36) ^ 1) hx0
      (by rw [nrm_x36]; norm_num)
    have dz := dsum36 2 (⟨-3, 7⟩ : r36) hz0 (by rw [nrm_z36])
    have c2 : ∀ u : r36, Real.sqrt ((QuadraticAlgebra.norm u : ℤ) : ℝ) ^ ((2 : ℕ) : ℤ) =
        Real.sqrt ((QuadraticAlgebra.norm u : ℤ) : ℝ) ^ 2 := fun u => by norm_cast
    simp_rw [c2] at dx dz ⊢
    rw [xval36] at dx ⊢
    rw [dx, dz, nrm_z36, sum_x, sum_z]
    norm_num [show QuadraticAlgebra.norm (3 : r36) = 9 by rw [nrm36]; norm_num [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]]
  have habs := H3 ⟨-3, 7⟩ hz0 (by convert hidx <;> decide)
  have hnx : ((QuadraticAlgebra.norm ((⟨0, 1⟩ : r36) ^ 1 * star (⟨0, 1⟩ : r36) ^ 1) : ℤ) : ℝ) = 9 := by
    rw [nrm_x36]; norm_num
  have hnz : ((QuadraticAlgebra.norm (⟨-3, 7⟩ : r36) : ℤ) : ℝ) = 135 := by
    rw [nrm_z36]; norm_num
  have e1 := congrArg (fun t : ℝ => t ^ 2) habs
  rw [Real.sq_sqrt (by rw [hnx]; norm_num), Real.sq_sqrt (by rw [hnz]; norm_num)] at e1
  rw [hnx, hnz] at e1
  norm_num at e1
