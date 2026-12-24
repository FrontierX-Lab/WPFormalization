import Papers.WP.Proof.Geometry.ActualCylinderAreaEstimate.Weight
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
namespace WP.V5.Stage1.CylinderAreaEstimate
open WP.V5.Stage1.CylinderCalibration WP.V5.Stage1.CylinderCompact
open WP.V5.Stage1.CompactCalibration WP.V5.Stage1.PeriodicPartition
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

theorem normalizedPoint_continuous (g:SL(2,ℝ)) (hg:2 < |Matrix.trace g.val|):
    Continuous (normalizedPoint g hg):=continuous_const_smul _

theorem cylinderTest_le_periodWeight (L R:ℝ) (z:ℍ):
    cylinderTest L R z≤periodWeight L (waistTime z):=by
  change (if 0<(z:ℂ).im then periodWeight L (waistTime z)*radialCutoff (waistRadius z/R) else 0)≤_
  rw [ite_eq_left (show 0<(z:ℂ).im from z.im_pos)]
  exact mul_le_of_le_one_right (periodWeight_bounds L _).1 (radialCutoff_bounds _).2

/-- Dominated convergence uses the actual FINITE WEIGHTED lift area.
There is no unweighted-area hypothesis on the infinite periodic cover. -/
theorem cylinder_bulk_tendsto_weighted_area
    (g:SL(2,ℝ)) (hg:2 < |Matrix.trace g.val|) (W:Set ℍ)
    (hfinite:(∫⁻z in W,cylinderWeight g hg z)≠⊤):
    Tendsto (fun n:ℕ=>∫z in W,cylinderTest (translationLength g) (n+1:ℝ)
      (normalizedPoint g hg z)) atTop (𝓝 ((∫⁻z in W,cylinderWeight g hg z).toReal)):=by
  have hi:IntegrableOn (fun z=>(cylinderWeight g hg z).toReal) W:=
    integrable_toReal_of_lintegral_ne_top (cylinderWeight_measurable g hg).aemeasurable hfinite
  have hc (n:ℕ):Continuous (fun z:ℍ=>cylinderTest (translationLength g) (n+1:ℝ)
      (normalizedPoint g hg z)):=
    ((cylinderTest_contDiff _ _ (translationLength_pos g hg) (by positivity)).continuous.comp
      UpperHalfPlane.continuous_coe).comp (normalizedPoint_continuous g hg)
  have hb (n:ℕ):∀ᵐz∂volume.restrict W,
      ‖cylinderTest (translationLength g) (n+1:ℝ) (normalizedPoint g hg z)‖≤
      (cylinderWeight g hg z).toReal:=by
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (cylinderTest_bounds _ _ _).1,cylinderWeight_toReal]
    exact cylinderTest_le_periodWeight _ _ _
  have hl:∀ᵐz∂volume.restrict W,
      Tendsto (fun n:ℕ=>cylinderTest (translationLength g) (n+1:ℝ) (normalizedPoint g hg z))
        atTop (𝓝 ((cylinderWeight g hg z).toReal)):=by
    apply Eventually.of_forall
    intro z
    apply tendsto_const_nhds.congr'
    filter_upwards [cylinderTest_diagonal_eventually_periodWeight (translationLength g)
      (normalizedPoint g hg z) (normalizedPoint g hg z).im_pos] with n hn
    rw [hn,cylinderWeight_toReal]
  have h:=tendsto_integral_of_dominated_convergence
    (fun z=>(cylinderWeight g hg z).toReal) (fun n=>(hc n).measurable.aestronglyMeasurable) hi hb hl
  have he:(∫z in W,(cylinderWeight g hg z).toReal)=(∫⁻z in W,cylinderWeight g hg z).toReal:=
    integral_toReal (cylinderWeight_measurable g hg).aemeasurable
      (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))
  rwa [he] at h

/-- Correct intrinsic error is y² Dchi(V), with a uniform C/R bound by
the ACTUAL period weight. V is not mistaken for the physical field F. -/
theorem cylinder_intrinsic_error_bound
    (g:SL(2,ℝ)) (hg:2 < |Matrix.trace g.val|) (W:Set ℍ)
    (hfinite:(∫⁻z in W,cylinderWeight g hg z)≠⊤):
    ∃C:ℝ,1≤C ∧ ∀R:ℝ,0<R→
      IntegrableOn (fun z:ℍ=>(normalizedPoint g hg z).im^2*
        fderiv ℝ (cylinderTest (translationLength g) R) (normalizedPoint g hg z)
          (waistField (normalizedPoint g hg z))) W ∧
      |∫z in W,(normalizedPoint g hg z).im^2*
        fderiv ℝ (cylinderTest (translationLength g) R) (normalizedPoint g hg z)
          (waistField (normalizedPoint g hg z))|≤
        C/R*(∫⁻z in W,cylinderWeight g hg z).toReal:=by
  obtain ⟨C,hC,herr⟩:=waistCutoff_uniform_error_bound
  have hi:IntegrableOn (fun z=>(cylinderWeight g hg z).toReal) W:=
    integrable_toReal_of_lintegral_ne_top (cylinderWeight_measurable g hg).aemeasurable hfinite
  refine ⟨C,hC,fun R hR=>?_⟩
  have hq:Continuous (fun z:ℍ=>((normalizedPoint g hg z:ℍ):ℂ)):=
    UpperHalfPlane.continuous_coe.comp (normalizedPoint_continuous g hg)
  have hv:Continuous (fun z:ℍ=>waistField (normalizedPoint g hg z)):=by
    rw [continuous_iff_continuousAt]
    intro z
    exact (waistField_contDiffAt _ (normalizedPoint g hg z).im_pos).continuousAt.comp
      (f:=fun v:ℍ=>((normalizedPoint g hg v):ℂ)) hq.continuousAt
  have hd:Continuous (fun z:ℍ=>fderiv ℝ (cylinderTest (translationLength g) R)
      (normalizedPoint g hg z) (waistField (normalizedPoint g hg z))):=
    (((cylinderTest_contDiff _ _ (translationLength_pos g hg) hR).continuous_fderiv (by simp)).comp hq).clm_apply hv
  have hc:Continuous (fun z:ℍ=>(normalizedPoint g hg z).im^2*
      fderiv ℝ (cylinderTest (translationLength g) R) (normalizedPoint g hg z)
        (waistField (normalizedPoint g hg z))):=
    ((UpperHalfPlane.continuous_im.comp (normalizedPoint_continuous g hg)).pow 2).mul hd
  have hb:∀ᵐz∂volume.restrict W,
      ‖(normalizedPoint g hg z).im^2*
        fderiv ℝ (cylinderTest (translationLength g) R) (normalizedPoint g hg z)
          (waistField (normalizedPoint g hg z))‖≤C/R*(cylinderWeight g hg z).toReal:=by
    apply Eventually.of_forall
    intro z
    let v:ℍ:=normalizedPoint g hg z
    have he:=herr R hR (periodWeight (translationLength g)) (v:ℂ) v.im_pos
      ((periodWeight_contDiff _).differentiable (by simp) _)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _),cylinderWeight_toReal]
    have hh:=mul_le_mul_of_nonneg_left he (sq_nonneg v.im)
    change v.im^2*|fderiv ℝ (cylinderTest (translationLength g) R) (v:ℂ) (waistField v)|≤
      C/R*periodWeight (translationLength g) (waistTime v)
    have hh1:v.im^2*|fderiv ℝ (cylinderTest (translationLength g) R) (v:ℂ) (waistField v)|≤
        v.im^2*(C/R*|periodWeight (translationLength g) (waistTime v)| *(1/v.im^2)):=hh
    rw [abs_of_nonneg (periodWeight_bounds _ _).1] at hh1
    convert hh1 using 1
    field_simp
  refine ⟨(hi.const_mul (C/R)).mono' hc.measurable.aestronglyMeasurable hb,?_⟩
  have he:(∫z in W,(cylinderWeight g hg z).toReal)=(∫⁻z in W,cylinderWeight g hg z).toReal:=
    integral_toReal (cylinderWeight_measurable g hg).aemeasurable
      (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))
  simpa only [Real.norm_eq_abs,integral_const_mul,he] using norm_integral_le_of_norm_le (hi.const_mul (C/R)) hb

theorem cylinder_intrinsic_error_tendsto_zero
    (g:SL(2,ℝ)) (hg:2 < |Matrix.trace g.val|) (W:Set ℍ)
    (hfinite:(∫⁻z in W,cylinderWeight g hg z)≠⊤):
    Tendsto (fun n:ℕ=>∫z in W,(normalizedPoint g hg z).im^2*
      fderiv ℝ (cylinderTest (translationLength g) (n+1:ℝ)) (normalizedPoint g hg z)
        (waistField (normalizedPoint g hg z))) atTop (𝓝 0):=by
  obtain ⟨C,_hC,herr⟩:=cylinder_intrinsic_error_bound g hg W hfinite
  have ht:Tendsto (fun n:ℕ=>(n+1:ℝ)) atTop atTop:=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have hl:Tendsto (fun n:ℕ=>C/(n+1:ℝ)*(∫⁻z in W,cylinderWeight g hg z).toReal) atTop (𝓝 0):=by
    have hq:Tendsto (fun n:ℕ=>C/(n+1:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop ht
    simpa only [zero_mul] using hq.mul_const ((∫⁻z in W,cylinderWeight g hg z).toReal)
  apply squeeze_zero_norm' (Eventually.of_forall (fun n=>?_)) hl
  simpa only [Real.norm_eq_abs] using (herr (n+1:ℝ) (by positivity)).2

/-- The same actual framed bulk tends to the finite weighted region area. -/
theorem cylinder_divergence_tendsto_weighted_area
    (g:SL(2,ℝ)) (hg:2 < |Matrix.trace g.val|) (W:Set ℍ)
    (hfinite:(∫⁻z in W,cylinderWeight g hg z)≠⊤):
    Tendsto (fun n:ℕ=>∫z in W,cylinderTest (translationLength g) (n+1:ℝ) (normalizedPoint g hg z)+
      (normalizedPoint g hg z).im^2*
        fderiv ℝ (cylinderTest (translationLength g) (n+1:ℝ)) (normalizedPoint g hg z)
          (waistField (normalizedPoint g hg z))) atTop (𝓝 ((∫⁻z in W,cylinderWeight g hg z).toReal)):=by
  have hi:IntegrableOn (fun z=>(cylinderWeight g hg z).toReal) W:=
    integrable_toReal_of_lintegral_ne_top (cylinderWeight_measurable g hg).aemeasurable hfinite
  have hm (n:ℕ):IntegrableOn (fun z:ℍ=>cylinderTest (translationLength g) (n+1:ℝ) (normalizedPoint g hg z)) W:=by
    apply hi.mono'
    · exact (((cylinderTest_contDiff _ _ (translationLength_pos g hg) (by positivity)).continuous.comp
        UpperHalfPlane.continuous_coe).comp (normalizedPoint_continuous g hg)).measurable.aestronglyMeasurable
    · apply Eventually.of_forall
      intro z
      rw [Real.norm_eq_abs,abs_of_nonneg (cylinderTest_bounds _ _ _).1,cylinderWeight_toReal]
      exact cylinderTest_le_periodWeight _ _ _
  obtain ⟨_C,_hC,herr⟩:=cylinder_intrinsic_error_bound g hg W hfinite
  have heq:(fun n:ℕ=>∫z in W,cylinderTest (translationLength g) (n+1:ℝ) (normalizedPoint g hg z)+
      (normalizedPoint g hg z).im^2*
        fderiv ℝ (cylinderTest (translationLength g) (n+1:ℝ)) (normalizedPoint g hg z)
          (waistField (normalizedPoint g hg z)))=
      (fun n:ℕ=>(∫z in W,cylinderTest (translationLength g) (n+1:ℝ) (normalizedPoint g hg z))+
        ∫z in W,(normalizedPoint g hg z).im^2*
          fderiv ℝ (cylinderTest (translationLength g) (n+1:ℝ)) (normalizedPoint g hg z)
            (waistField (normalizedPoint g hg z))):=by
    funext n
    exact integral_add (hm n) (herr (n+1:ℝ) (by positivity)).1
  rw [heq]
  simpa only [add_zero] using (cylinder_bulk_tendsto_weighted_area g hg W hfinite).add
    (cylinder_intrinsic_error_tendsto_zero g hg W hfinite)

end WP.V5.Stage1.CylinderAreaEstimate
