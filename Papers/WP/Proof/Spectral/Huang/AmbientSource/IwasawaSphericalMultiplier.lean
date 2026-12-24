import Papers.WP.Proof.Spectral.Huang.AmbientSource.IwasawaAbelCoordinates
import Papers.WP.Proof.Spectral.Huang.AmbientSource.ActualHyperbolicOrbitalRow
import Papers.WP.Proof.Spectral.Huang.AmbientSource.PeriodizedAbelKernel

/-! The actual free-plane Abel multiplier at the base point. Both physical
area and the complex power of height use the original Iwasawa coordinates. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.AmbientSpectral

open WP.V5.Spectral.DetectorProof
open MeasureTheory Set Filter
open scoped UpperHalfPlane ENNReal MatrixGroups

private theorem measurable_radial_height_wave (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (r : ℂ) (z : ℍ) :
    Measurable (fun w : ℍ => (radialKernel f (dist z w):ℂ) *
      Complex.exp (((1/2:ℂ)+Complex.I*r)*(Real.log w.im:ℂ))) :=
  (Complex.continuous_ofReal.measurable.comp
    ((actual_radialKernel_measurable f hSmooth).comp (continuous_const.dist continuous_id).measurable)).mul (by
      apply Complex.continuous_exp.measurable.comp
      exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (Real.measurable_log.comp UpperHalfPlane.continuous_im.measurable)))

private theorem iwasawa_radial_eq (f : ℝ → ℝ) (p : ℝ × ℝ) :
    radialKernel f (dist UpperHalfPlane.I (iwasawaPoint p)) =
    radialKernel f (Real.arcosh (Real.cosh p.1+p.2^2/2)) := by
  rw [← iwasawa_cosh_dist_I, Real.arcosh_cosh dist_nonneg]

private theorem iwasawa_weight_eq (r : ℂ) (p : ℝ × ℝ) :
    (Real.exp (-p.1/2):ℂ) *
      Complex.exp (((1/2:ℂ)+Complex.I*r)*(Real.log (iwasawaPoint p).im:ℂ)) =
      Complex.exp (Complex.I*r*(p.1:ℂ)) := by
  rw [iwasawaPoint_im,Real.log_exp,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem iwasawa_fourier_prod_integrable (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hSupport : HasCompactSupport f)
    (hEven : Function.Even f) (T : ℝ) (hf : ∀ u > T, f u = 0)
    (r : ℂ) :
    Integrable (fun p : ℝ × ℝ => (radialKernel f (Real.arcosh (Real.cosh p.1+p.2^2/2)):ℂ) *
      Complex.exp (Complex.I*r*(p.1:ℂ))) ((volume : Measure ℝ).prod volume) := by
  let q := fun p : ℝ × ℝ => radialKernel f (Real.arcosh (Real.cosh p.1+p.2^2/2))
  let E := fun u : ℝ => Complex.exp (Complex.I*r*(u:ℂ))
  let Q := fun p : ℝ × ℝ => (q p:ℂ)*E p.1
  let C := ∫ t : ℝ, ‖deriv f t‖
  have hq : Measurable q := (actual_radialKernel_measurable f hSmooth).comp (by
    unfold Real.arcosh
    fun_prop)
  have hE : Continuous E := by unfold E; fun_prop
  have hQ : Measurable Q := (Complex.continuous_ofReal.measurable.comp hq).mul
    (hE.measurable.comp measurable_fst)
  apply (integrable_prod_iff hQ.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun u => ?_),?_⟩
  · have hi := (horocyclic_abel_integral f hSmooth hSupport hEven u).1
    simpa only [Q,q,Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integrable_comp hi).mul_const (E u)
  · have hB : Integrable ((Icc (-T) T).indicator (fun u => C*‖E u‖)) :=
      ((continuous_const.mul hE.norm).continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator
        measurableSet_Icc
    apply hB.mono' hQ.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    apply ae_of_all
    intro u
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    change (∫ v : ℝ, ‖Q (u,v)‖) ≤ (Icc (-T) T).indicator (fun x => C*‖E x‖) u
    by_cases hu : u ∈ Icc (-T) T
    · rw [indicator_of_mem hu]
      have he : (∫ v : ℝ, ‖Q (u,v)‖) = (∫ v : ℝ, ‖q (u,v)‖)*‖E u‖ := by
        simp only [Q,norm_mul,Complex.norm_real,integral_mul_const]
      rw [he]
      exact mul_le_mul_of_nonneg_right (horocyclic_abel_integral f hSmooth hSupport hEven u).2.2
        (norm_nonneg _)
    · rw [indicator_of_notMem hu]
      have hU : T < |u| := lt_of_not_ge (by rwa [abs_le])
      have hQ0 (v : ℝ) : q (u,v) = 0 := by
        apply radialKernel_zero_outside f T hf
        refine hU.le.trans ?_
        change |u| ≤ Real.arcosh (Real.cosh u+v^2/2)
        rw [← Real.arcosh_cosh (abs_nonneg u),Real.cosh_abs]
        apply (Real.arcosh_le_arcosh (Real.cosh_pos _) (by positivity)).2
        exact le_add_of_nonneg_right (by positivity)
      simp only [Q,hQ0,Complex.ofReal_zero,zero_mul,norm_zero,integral_zero,le_refl]

/-- The spherical test at `i` has the exact Huang Fourier multiplier on the
literal hyperbolic area. Complex frequencies include complementary spectrum. -/
theorem actual_abel_spherical_multiplier_at_i (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hSupport : HasCompactSupport f)
    (hEven : Function.Even f) (T : ℝ) (hf : ∀ u > T, f u = 0)
    (r : ℂ) :
    let F := fun z : ℍ => (radialKernel f (dist UpperHalfPlane.I z):ℂ) *
      Complex.exp (((1/2:ℂ)+Complex.I*r)*(Real.log z.im:ℂ))
    Integrable F ∧ (∫ z : ℍ, F z) = ∫ u : ℝ, (f u:ℂ)*Complex.exp (-Complex.I*r*(u:ℂ)) := by
  dsimp only
  let F := fun z : ℍ => (radialKernel f (dist UpperHalfPlane.I z):ℂ) *
    Complex.exp (((1/2:ℂ)+Complex.I*r)*(Real.log z.im:ℂ))
  let Q := fun p : ℝ × ℝ => (radialKernel f (Real.arcosh (Real.cosh p.1+p.2^2/2)):ℂ) *
    Complex.exp (Complex.I*r*(p.1:ℂ))
  have hF : Measurable F := measurable_radial_height_wave f hSmooth r UpperHalfPlane.I
  let D := fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-p.1/2))
  have hD : Measurable D := by unfold D; fun_prop
  have hDF : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), D p < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hWeighted : (fun p => (D p).toReal • F (iwasawaPoint p)) = Q := by
    funext p
    simp only [D,F,Q,ENNReal.toReal_ofReal (Real.exp_pos _).le,Complex.real_smul,
      iwasawa_radial_eq f p]
    rw [mul_left_comm, iwasawa_weight_eq r p]
  have hQ := iwasawa_fourier_prod_integrable f hSmooth hSupport hEven T hf r
  have hIP : Integrable (fun p => F (iwasawaPoint p)) iwasawaArea := by
    apply (integrable_withDensity_iff_integrable_smul' hD hDF).mpr
    rw [hWeighted,Measure.volume_eq_prod]
    exact hQ
  have hMap : Integrable F (Measure.map iwasawaPoint iwasawaArea) :=
    (integrable_map_measure hF.aestronglyMeasurable iwasawaPoint_measurePreserving.measurable.aemeasurable).mpr hIP
  rw [iwasawaPoint_measurePreserving.map_eq] at hMap
  refine ⟨hMap,?_⟩
  change (∫ z : ℍ, F z) = _
  rw [← iwasawaPoint_measurePreserving.map_eq,
    integral_map iwasawaPoint_measurePreserving.measurable.aemeasurable hF.aestronglyMeasurable]
  change (∫ p, F (iwasawaPoint p) ∂volume.withDensity D) = _
  rw [integral_withDensity_eq_integral_toReal_smul hD hDF,hWeighted,Measure.volume_eq_prod,integral_prod Q hQ]
  have hRow (u : ℝ) : (∫ v : ℝ, Q (u,v)) = (f u:ℂ)*Complex.exp (Complex.I*r*(u:ℂ)) := by
    simp only [Q,integral_mul_const,integral_complex_ofReal,
      (horocyclic_abel_integral f hSmooth hSupport hEven u).2.1]
  simp_rw [hRow]
  let H := fun u : ℝ => (f u:ℂ)*Complex.exp (Complex.I*r*(u:ℂ))
  have hNeg : (fun u : ℝ => H (-u)) = (fun u : ℝ => (f u:ℂ)*Complex.exp (-Complex.I*r*(u:ℂ))) := by
    funext u
    simp only [H,hEven u,Complex.ofReal_neg,mul_neg,neg_mul]
  change (∫ u : ℝ, H u) = _
  rw [← hNeg]
  exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding H).symm

open WP.Geometry.HyperbolicModel.Axial AxisClassification in
/-- The actual free-plane operator acts on each height wave by the printed
multiplier, at every physical center. -/
theorem actual_abel_height_wave_multiplier (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hSupport : HasCompactSupport f)
    (hEven : Function.Even f) (T : ℝ) (hf : ∀ u > T, f u = 0)
    (r : ℂ) (z : ℍ) :
    let wave := fun w : ℍ => Complex.exp (((1/2:ℂ)+Complex.I*r)*(Real.log w.im:ℂ))
    let F := fun w : ℍ => (radialKernel f (dist z w):ℂ)*wave w
    Integrable F ∧ (∫ w : ℍ, F w) =
      (∫ u : ℝ, (f u:ℂ)*Complex.exp (-Complex.I*r*(u:ℂ)))*wave z := by
  dsimp only
  let wave := fun w : ℍ => Complex.exp (((1/2:ℂ)+Complex.I*r)*(Real.log w.im:ℂ))
  let F := fun w : ℍ => (radialKernel f (dist z w):ℂ)*wave w
  let K := fun w : ℍ => (radialKernel f (dist UpperHalfPlane.I w):ℂ)*wave w
  let g := unipotent z.re * diagonal (Real.log z.im)
  have hIm (w : ℍ) : (g • w).im = z.im*w.im := by
    rw [show g • w = unipotent z.re • (diagonal (Real.log z.im) • w) from mul_smul _ _ _,
      unipotent_smul,UpperHalfPlane.vadd_im,diagonal_smul_im,Real.exp_log z.im_pos]
  have hg : g • UpperHalfPlane.I = z := by
    apply UpperHalfPlane.ext_re_im
    · rw [show g • UpperHalfPlane.I = unipotent z.re •
          (diagonal (Real.log z.im) • UpperHalfPlane.I) from mul_smul _ _ _,
        unipotent_smul,UpperHalfPlane.vadd_re,diagonal_smul,UpperHalfPlane.pos_real_re]
      rw [show (UpperHalfPlane.I : ℍ).re = 0 by rfl,mul_zero]
      ring
    · rw [hIm,show (UpperHalfPlane.I : ℍ).im = 1 by rfl,mul_one]
  have hAct : (fun w : ℍ => F (g • w)) = fun w => K w*wave z := by
    funext w
    have hDist : dist z (g • w) = dist UpperHalfPlane.I w := by
      conv_lhs => rw [← hg]
      exact (isometry_smul ℍ g).dist_eq _ _
    have hW : wave (g • w) = wave w*wave z := by
      simp only [wave,hIm,Real.log_mul z.im_ne_zero w.im_ne_zero,Complex.ofReal_add,mul_add,Complex.exp_add]
      rw [mul_comm]
    simp only [F,K,hDist,hW,mul_assoc]
  have hMeas : Measurable F := measurable_radial_height_wave f hSmooth r z
  have hMP : MeasurePreserving (fun w : ℍ => g • w) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ g) volume
  have hBase := actual_abel_spherical_multiplier_at_i f hSmooth hSupport hEven T hf r
  have hInt : Integrable (fun w : ℍ => F (g • w)) := by
    rw [hAct]
    exact hBase.1.mul_const (wave z)
  have hFin : Integrable F (Measure.map (fun w : ℍ => g • w) volume) :=
    (integrable_map_measure hMeas.aestronglyMeasurable hMP.measurable.aemeasurable).mpr hInt
  rw [hMP.map_eq] at hFin
  refine ⟨hFin,?_⟩
  change (∫ w : ℍ, F w) = _
  rw [← hMP.map_eq,integral_map hMP.measurable.aemeasurable hMeas.aestronglyMeasurable,hAct,
    integral_mul_const,hBase.2]

end WP.V5.AmbientSpectral
