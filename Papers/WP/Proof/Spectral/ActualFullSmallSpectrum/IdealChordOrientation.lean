import Papers.WP.Proof.Geometry.DeterminantGeometry

/-! Strict alternation on the ideal circle is stable under simultaneous
approximation of its four endpoints. -/

noncomputable section
set_option autoImplicit false

open Set Metric

namespace WP.V5.Local.CoreCover

open WP.Geometry.EuclideanConvexFan

private theorem continuousAffine_complex_components (f : ℂ →ᴬ[ℝ] ℝ) (z : ℂ) :
    f z = f.contLinear 1 * z.re + f.contLinear Complex.I * z.im + f 0 := by
  have he := f.toAffineMap.map_vadd (0 : ℂ) z
  change f (z + 0) = f.contLinear z + f 0 at he
  rw [add_zero] at he
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm
  calc
    f z = f.contLinear z + f 0 := he
    _ = f.contLinear (z.re • (1 : ℂ) + z.im • Complex.I) + f 0 :=
      congrArg (fun w => f.contLinear w + f 0) hz
    _ = _ := by rw [map_add, map_smul, map_smul]; simp only [smul_eq_mul]; ring

/-- Every strict affine separation by the line through the two endpoints
implies a strict alternation determinant. -/
theorem idealChordOrient_product_neg_of_affine
    {a b u v : ℂ} (hne : a ≠ b) (f : ℂ →ᴬ[ℝ] ℝ)
    (ha : f a = 0) (hb : f b = 0) (hu : 0 < f u) (hv : f v < 0) :
    orient a b u * orient a b v < 0 := by
  let A := f.contLinear 1
  let B := f.contLinear Complex.I
  have hf (z : ℂ) : f z = A * (z.re - a.re) + B * (z.im - a.im) := by
    have h := continuousAffine_complex_components f a
    rw [ha] at h
    have hz := continuousAffine_complex_components f z
    dsimp only [A, B]
    linarith only [h, hz]
  have hRel : A * (b.re - a.re) + B * (b.im - a.im) = 0 := (hf b).symm.trans hb
  have hF : f u * f v < 0 := mul_neg_of_pos_of_neg hu hv
  by_contra! h
  by_cases hR : b.re = a.re
  · have hI : b.im - a.im ≠ 0 := sub_ne_zero.mpr fun he => hne (Complex.ext hR.symm he.symm)
    have hZero : B = 0 := by
      rw [hR, sub_self, mul_zero, zero_add, mul_eq_zero] at hRel
      exact hRel.resolve_right hI
    simp only [orient, cross, Complex.sub_re, Complex.sub_im] at h
    rw [hR, sub_self, zero_mul, zero_sub, zero_mul, zero_sub, neg_mul_neg] at h
    have hNN := mul_nonneg (sq_nonneg A) h
    rw [hf u, hf v, hZero, zero_mul, add_zero, zero_mul, add_zero] at hF
    have hEq : A ^ 2 * ((b.im - a.im) * (u.re - a.re) * ((b.im - a.im) * (v.re - a.re))) =
        (b.im - a.im) ^ 2 * ((A * (u.re - a.re)) * (A * (v.re - a.re))) := by ring
    rw [hEq] at hNN
    exact (not_lt_of_ge hNN) (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hI) hF)
  · have hR' := sub_ne_zero.mpr hR
    have hMul (w : ℂ) : (b.re - a.re) * f w = B * orient a b w := by
      rw [hf w]
      simp only [orient, cross, Complex.sub_re, Complex.sub_im]
      linear_combination (w.re - a.re) * hRel
    have hNN := mul_nonneg (sq_nonneg B) h
    have hEq : (b.re - a.re) ^ 2 * (f u * f v) =
        ((b.re - a.re) * f u) * ((b.re - a.re) * f v) := by ring
    rw [← mul_assoc] at hNN
    have hIdent : (b.re - a.re) ^ 2 * (f u * f v) =
        B ^ 2 * orient a b u * orient a b v := by
      rw [hEq, hMul u, hMul v]; ring
    have hNeg := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hR') hF
    rw [hIdent] at hNeg
    exact (not_lt_of_ge hNN) hNeg

/-- Approximate strict alternation in the two ideal closed sets by endpoints
in the underlying sets. -/
theorem exists_ideal_alternation_of_closure
    {A B : Set ℂ} {a b u v : ℂ} (ha : a ∈ closure A) (hb : b ∈ closure A)
    (hu : u ∈ closure B) (hv : v ∈ closure B)
    (h : orient a b u * orient a b v < 0) :
    ∃ p ∈ A, ∃ q ∈ A, ∃ w ∈ B, ∃ z ∈ B,
      orient p q w * orient p q z < 0 := by
  let F : (ℂ × ℂ) × (ℂ × ℂ) → ℝ := fun w =>
    orient w.1.1 w.1.2 w.2.1 * orient w.1.1 w.1.2 w.2.2
  have hF : Continuous F := by unfold F orient cross; fun_prop
  have hOpen : IsOpen (F ⁻¹' Iio 0) := isOpen_Iio.preimage hF
  have hC : ((a, b), (u, v)) ∈ closure ((A ×ˢ A) ×ˢ (B ×ˢ B)) := by
    simpa only [closure_prod_eq, mem_prod] using And.intro (And.intro ha hb) (And.intro hu hv)
  obtain ⟨⟨⟨p,q⟩,⟨w,z⟩⟩, hS, hT⟩ := mem_closure_iff.mp hC _ hOpen h
  exact ⟨p,hT.1.1,q,hT.1.2,w,hT.2.1,z,hT.2.2,hS⟩

private theorem normSq_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have h := congrArg (fun r : ℝ => r ^ 2) hz
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at h
  simpa only [pow_two] using h

private theorem unit_dot_strict {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) :
    u.re * v.re + u.im * v.im < 1 := by
  have hD : 0 < dist u v ^ 2 := sq_pos_of_pos (dist_pos.mpr hne)
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im] at hD
  nlinarith only [normSq_eq_one hu, normSq_eq_one hv, hD]

/-- Three different ideal points cannot lie on a single chord line. -/
theorem idealChordOrient_ne_zero_of_unit {a b c : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    orient a b c ≠ 0 := by
  intro hOrient
  simp only [orient, cross, Complex.sub_re, Complex.sub_im] at hOrient
  obtain ⟨t, hR, hI⟩ : ∃ t : ℝ,
      c.re = a.re + t * (b.re-a.re) ∧ c.im = a.im + t * (b.im-a.im) := by
    by_cases h : b.re = a.re
    · have hne : b.im - a.im ≠ 0 := sub_ne_zero.mpr fun he => hab (Complex.ext h.symm he.symm)
      have hCR : c.re = a.re := by
        rw [h, sub_self, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hOrient
        exact sub_eq_zero.mp (hOrient.resolve_left hne)
      refine ⟨(c.im-a.im)/(b.im-a.im), by simp [h,hCR], ?_⟩
      field_simp
      ring
    · have hn := sub_ne_zero.mpr h
      refine ⟨(c.re-a.re)/(b.re-a.re), ?_, ?_⟩
      · field_simp; ring
      · field_simp
        linear_combination hOrient
  have ht0 : t ≠ 0 := fun he => hac (Complex.ext (by simpa [he] using hR.symm) (by simpa [he] using hI.symm))
  have ht1 : t ≠ 1 := fun he => hbc (Complex.ext (by rw [he] at hR; linarith only [hR])
    (by rw [he] at hI; linarith only [hI]))
  have hSq : 0 < (b.re-a.re)^2 + (b.im-a.im)^2 := by nlinarith only [(normSq_eq_one ha),
    (normSq_eq_one hb), (unit_dot_strict ha hb hab)]
  have hNN := normSq_eq_one hc
  rw [hR,hI] at hNN
  have hEq : (t * (t - 1)) * ((b.re-a.re)^2 + (b.im-a.im)^2) = 0 := by
    linear_combination hNN - t * (normSq_eq_one hb) + (t - 1) * (normSq_eq_one ha)
  exact (mul_ne_zero (mul_ne_zero ht0 (sub_ne_zero.mpr ht1)) hSq.ne') hEq

/-- Of the three opposite pairings through a chosen ideal triple, at least
one alternates with the fourth distinct ideal point. -/
theorem ideal_four_points_alternate {a b c d : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    orient a b c * orient a b d < 0 ∨
      orient b c a * orient b c d < 0 ∨
      orient c a b * orient c a d < 0 := by
  by_contra! h
  have hδ := idealChordOrient_ne_zero_of_unit ha hb hc hab hac hbc
  have hCycle₁ := orient_cyclic a b c
  have hCycle₂ := orient_cyclic b c a
  have hHull : d ∈ convexHull ℝ ({a, b, c} : Set ℂ) := by
    rcases lt_or_gt_of_ne hδ with hNeg | hPos
    · have hNeg₁ : orient b c a < 0 := hCycle₁ ▸ hNeg
      have hNeg₂ : orient c a b < 0 := hCycle₂ ▸ hNeg₁
      have hFlip := triangle_of_orient b a c d
        (by rw [orient_reverse]; exact neg_pos.mpr hNeg)
        (by rw [orient_reverse]; exact neg_nonneg.mpr (nonpos_of_mul_nonneg_right h.1 hNeg))
        (by rw [orient_reverse]; exact neg_nonneg.mpr (nonpos_of_mul_nonneg_right h.2.2 hNeg₂))
        (by rw [orient_reverse]; exact neg_nonneg.mpr (nonpos_of_mul_nonneg_right h.2.1 hNeg₁))
      rwa [show ({b, a, c} : Set ℂ) = {a, b, c} by ext z; simp [or_left_comm]] at hFlip
    · exact triangle_of_orient a b c d hPos (nonneg_of_mul_nonneg_right h.1 hPos)
        (nonneg_of_mul_nonneg_right h.2.1 (hCycle₁ ▸ hPos))
        (nonneg_of_mul_nonneg_right h.2.2 (hCycle₂ ▸ (hCycle₁ ▸ hPos)))
  let f : ℂ →L[ℝ] ℝ := d.re • Complex.reCLM + d.im • Complex.imCLM
  have hF (w : ℂ) : f w = d.re * w.re + d.im * w.im := by
    simp only [f, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  have hSub : ({a,b,c} : Set ℂ) ⊆ f ⁻¹' Iio 1 := by
    intro w hw
    change f w < 1
    rw [hF]
    rcases mem_insert_iff.mp hw with rfl | hw
    · exact unit_dot_strict hd ha had.symm
    rcases mem_insert_iff.mp hw with rfl | hw
    · exact unit_dot_strict hd hb hbd.symm
    obtain rfl := mem_singleton_iff.mp hw
    exact unit_dot_strict hd hc hcd.symm
  have hlt : f d < 1 := (convexHull_min hSub ((convex_Iio 1).linear_preimage f.toLinearMap)) hHull
  rw [hF] at hlt
  nlinarith only [normSq_eq_one hd, hlt]

end WP.V5.Local.CoreCover
