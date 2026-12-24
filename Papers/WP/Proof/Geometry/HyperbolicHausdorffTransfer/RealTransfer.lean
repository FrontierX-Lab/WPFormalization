import Papers.WP.Proof.Geometry.HyperbolicHausdorffTransfer.IntegralTransfer
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Topology UpperHalfPlane
open scoped ENNReal
namespace WP.V5.Stage1.HyperbolicH1

/-- A real nonnegative Borel test with a finite genuine hyperbolic H1
integral has a true integrable weighted Euclidean counterpart and the
EXACT coefficient-one bound. No quotient/model area is assumed. -/
theorem weighted_euclidean_integrable_and_integral_le
    (S:Set ℍ) (hS:MeasurableSet S) (f:ℂ → ℝ) (hf:Measurable f)
    (hn:∀w,0≤f w)
    (hi:IntegrableOn (fun z:ℍ=>f (z:ℂ)) S (Measure.hausdorffMeasure 1:Measure ℍ)):
    IntegrableOn (fun w:ℂ=>f w/w.im) (UpperHalfPlane.coe '' S) (Measure.hausdorffMeasure 1:Measure ℂ) ∧
      (∫w in UpperHalfPlane.coe '' S,f w/w.im ∂(Measure.hausdorffMeasure 1:Measure ℂ))≤
        ∫z in S,f (z:ℂ) ∂(Measure.hausdorffMeasure 1:Measure ℍ):=by
  have he (w:ℂ):ENNReal.ofReal (f w/w.im)=ENNReal.ofReal (f w)*ENNReal.ofReal (1/w.im):=by
    rw [div_eq_mul_inv,ENNReal.ofReal_mul (hn w),one_div]
  have hnn:=weighted_euclidean_lintegral_le_hyperbolic S hS (fun w=>ENNReal.ofReal (f w)) (by fun_prop)
  simp_rw [←he] at hnn
  have hp:0≤ᵐ[(Measure.hausdorffMeasure 1:Measure ℍ).restrict S] (fun z:ℍ=>f (z:ℂ)):=
    Eventually.of_forall (fun z=>hn (z:ℂ))
  have hfinite:(∫⁻z in S,ENNReal.ofReal (f (z:ℂ)) ∂(Measure.hausdorffMeasure 1:Measure ℍ))≠⊤:=
    (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable hp).mpr hi
  have hSn:MeasurableSet (UpperHalfPlane.coe '' S):=
    UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hS
  have hnE:0≤ᵐ[(Measure.hausdorffMeasure 1:Measure ℂ).restrict (UpperHalfPlane.coe '' S)] (fun w:ℂ=>f w/w.im):=by
    filter_upwards [ae_restrict_mem hSn] with w hw
    obtain ⟨z,_hz,rfl⟩:=hw
    exact div_nonneg (hn _) z.im_pos.le
  have hgm:AEStronglyMeasurable (fun w:ℂ=>f w/w.im)
      ((Measure.hausdorffMeasure 1:Measure ℂ).restrict (UpperHalfPlane.coe '' S)):=
    (hf.div Complex.continuous_im.measurable).aestronglyMeasurable
  have hg:IntegrableOn (fun w:ℂ=>f w/w.im) (UpperHalfPlane.coe '' S) (Measure.hausdorffMeasure 1:Measure ℂ):=
    (lintegral_ofReal_ne_top_iff_integrable hgm hnE).mp (ne_top_of_le_ne_top hfinite hnn)
  refine ⟨hg,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hg hnE,←ofReal_integral_eq_lintegral_ofReal hi hp] at hnn
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hp)).mp hnn

end WP.V5.Stage1.HyperbolicH1
