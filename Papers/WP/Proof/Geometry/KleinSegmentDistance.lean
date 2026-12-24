import Papers.WP.Proof.Geometry.FiniteTriangleSLNormalization
import Papers.WP.Proof.Geometry.KleinVerticalSideTails

/-! The original finite Klein chord has the expected metric betweenness. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.Geometry.HyperbolicGaussBonnet

open WP.Geometry.HyperbolicDirichlet WP.Geometry.RetainedSides

private theorem vertical_klein_segment_im_between
    (p q z : ℍ) (hp : p.re = 0) (hq : q.re = 0) (h : klein z ∈ segment ℝ (klein p) (klein q)) :
    z.re = 0 ∧ z.im ∈ uIcc p.im q.im := by
  obtain ⟨a,b,ha,hb,hab,he⟩ := h
  have hz : z.re = 0 := by
    apply (kleinVerticalForm_zero_iff 0 z).mp
    rw [←he,WP.Geometry.HyperbolicDirichlet.kleinVerticalForm_combo _ _ _ _ _ hab,
      (kleinVerticalForm_zero_iff 0 p).mpr hp,(kleinVerticalForm_zero_iff 0 q).mpr hq]
    ring
  have hi := congrArg Complex.im he
  simp only [Complex.add_im,Complex.smul_im,smul_eq_mul] at hi
  refine ⟨hz,?_⟩
  have hEndpoint (u v : ℍ) (hu : u.re = 0) (hv : v.re = 0) (hUV : u.im ≤ v.im)
      (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hSum : A+B = 1)
      (hI : A*(klein u).im+B*(klein v).im = (klein z).im) :
      z.im ∈ Icc u.im v.im := by
    have hK := (klein_im_le_iff_of_re_eq u v (hu.trans hv.symm)).mpr hUV
    have h₀ : (klein u).im ≤ (klein z).im := by
      nlinarith only [hI,mul_nonneg hB (sub_nonneg.mpr hK),
        congrArg (fun c : ℝ => c*(klein u).im) hSum]
    have h₁ : (klein z).im ≤ (klein v).im := by
      nlinarith only [hI,mul_nonneg hA (sub_nonneg.mpr hK),
        congrArg (fun c : ℝ => c*(klein v).im) hSum]
    exact ⟨(klein_im_le_iff_of_re_eq u z (hu.trans hz.symm)).mp h₀,
      (klein_im_le_iff_of_re_eq z v (hz.trans hv.symm)).mp h₁⟩
  rcases le_total p.im q.im with hle | hge
  · rw [uIcc_of_le hle]
    exact hEndpoint p q hp hq hle a b ha hb hab hi
  · rw [uIcc_of_ge hge]
    exact hEndpoint q p hq hp hge b a hb ha (by rw [add_comm]; exact hab)
      (by rw [add_comm]; exact hi)

/-- All intermediate original Klein points have metric distances that
add up to the original hyperbolic distance of the two endpoints. -/
theorem dist_add_dist_of_mem_klein_segment (p q z : ℍ)
    (h : klein z ∈ segment ℝ (klein p) (klein q)) :
    dist p z + dist z q = dist p q := by
  obtain ⟨S,hp,hq⟩ := canonical_exists_pair_vertical p q
  have hc := (kleinAction_mem_segment_iff (Matrix.SpecialLinearGroup.mapGL ℝ S)
    (klein p) (klein q) (klein z) (klein_norm_lt_one _).le (klein_norm_lt_one _).le
    (klein_norm_lt_one _).le).mpr h
  simp only [kleinAction_klein] at hc
  obtain ⟨hz,hBetween⟩ := vertical_klein_segment_im_between (S • p) (S • q) (S • z) hp hq hc
  have he : dist (S • p) (S • z) + dist (S • z) (S • q) = dist (S • p) (S • q) := by
    rw [UpperHalfPlane.dist_of_re_eq (hp.trans hz.symm),
      UpperHalfPlane.dist_of_re_eq (hz.trans hq.symm),
      UpperHalfPlane.dist_of_re_eq (hp.trans hq.symm)]
    rcases le_total (S • p).im (S • q).im with hle | hge
    · rw [uIcc_of_le hle] at hBetween
      have h₀ := Real.log_le_log (S • p).im_pos hBetween.1
      have h₁ := Real.log_le_log (S • z).im_pos hBetween.2
      rw [Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h₀),
        abs_of_nonpos (sub_nonpos.mpr h₁),abs_of_nonpos (sub_nonpos.mpr (h₀.trans h₁))]
      ring
    · rw [uIcc_of_ge hge] at hBetween
      have h₀ := Real.log_le_log (S • q).im_pos hBetween.1
      have h₁ := Real.log_le_log (S • z).im_pos hBetween.2
      rw [Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h₁),
        abs_of_nonneg (sub_nonneg.mpr h₀),abs_of_nonneg (sub_nonneg.mpr (h₀.trans h₁))]
      ring
  simpa only [(isometry_smul ℍ S).dist_eq] using he

end WP.Geometry.HyperbolicGaussBonnet
