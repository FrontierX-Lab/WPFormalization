import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneAbelAverage
import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneSegment

/-! Remove the compact support truncation and integrate the Abel parameter. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Topology ContDiff

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.CutoffSmoothing
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.OriginalWeakForm

open WP.V5.Spectral.PlanarCutoffs.TimeOne.Compact

def differenceConstant : ℝ :=
  mass⁻¹ * 4 * comparison * ∫ w in Ioi (0 : ℝ), (1 + w ^ 2)⁻¹

theorem differenceConstant_pos : 0 < differenceConstant := by
  have h : 0 < ∫ w in Ioi (0 : ℝ), (1 + w ^ 2)⁻¹ := by
    refine (integral_pos_iff_support_of_nonneg (fun _ => by positivity)
      integrable_inv_one_add_sq.integrableOn).mpr ?_
    have he : Function.support (fun x : ℝ => (1 + x ^ 2)⁻¹) = univ :=
      eq_univ_of_forall fun x => by change (1 + x ^ 2)⁻¹ ≠ (0 : ℝ); positivity
    rw [he,Measure.restrict_apply_univ]
    simp
  have := mass_pos
  have := comparison_pos
  unfold differenceConstant
  positivity

theorem average_difference {g : Plane → ℝ} {gx gy : Plane → ℂ}
    (h : WeakGradientOn upperPlane (fun v => (g v : ℂ)) gx gy)
    (hf : Measurable (g ∘ planeCoordinates))
    (hr : ∀ q, g (planeCoordinates q) ∈ Icc (0 : ℝ) 1)
    (p : ℍ) (hm : moment gx gy p ≠ ⊤) {v : Plane} (hv : basisDirection v) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ z : ℍ, planeCoordinates z = planeCoordinates p + t • v ∧
      ‖average (g ∘ planeCoordinates) z - average (g ∘ planeCoordinates) p‖ ≤
        differenceConstant / p.im * Real.sqrt (moment gx gy p).toReal * ‖t‖ := by
  let f := g ∘ planeCoordinates
  have hI (q : ℍ) : IntegrableOn (abelAverage f q) (Ioi 0) volume :=
    (abel_average_integrable hf hr q).integral_prod_right
  filter_upwards [segment_bound h p hm hv] with t ht
  obtain ⟨z,hz,hest⟩ := ht
  refine ⟨z,hz,?_⟩
  let c := 2 / p.im * slopeCost gx gy p * ‖t‖
  have hb (w : ℝ) (hw : 0 < w) :
      ‖abelAverage f z w - abelAverage f p w‖ ≤ c * (1 + w ^ 2)⁻¹ := by
    have ht := ((truncation_limit hf hr z hw).sub (truncation_limit hf hr p hw)).norm
    apply le_of_tendsto ht
    refine Eventually.of_forall fun n => ?_
    exact (hest n w hw).trans_eq (by unfold c; ring)
  have hi : ‖∫ w in Ioi (0 : ℝ), abelAverage f z w - abelAverage f p w‖ ≤
      ∫ w in Ioi (0 : ℝ), c * (1 + w ^ 2)⁻¹ := by
    refine norm_integral_le_of_norm_le
      (integrable_inv_one_add_sq.integrableOn.const_mul c) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact hb w hw
  rw [average_abel hf hr z,average_abel hf hr p,← mul_sub,
    ← integral_sub (hI z) (hI p), norm_mul,
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr mass_pos.le) (by norm_num : (0 : ℝ) ≤ 2))]
  refine (mul_le_mul_of_nonneg_left hi
    (mul_nonneg (inv_nonneg.mpr mass_pos.le) (by norm_num : (0 : ℝ) ≤ 2))).trans_eq ?_
  rw [integral_const_mul]
  unfold c differenceConstant slopeCost
  ring

theorem line_norm_of_differences (f : Plane → ℝ) (p v : Plane) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ᶠ t : ℝ in 𝓝 0, ‖f (p + t • v) - f p‖ ≤ B * ‖t‖) :
    ‖lineDeriv ℝ f p v‖ ≤ B := by
  by_cases hd : LineDifferentiableAt ℝ f p v
  · apply le_of_tendsto hd.hasLineDerivAt.tendsto_slope_zero.norm
    filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with t ht hi
    have hpos := norm_pos_iff.mpr (show t ≠ 0 from ht)
    rw [norm_smul,norm_inv,inv_mul_le_iff₀ hpos,mul_comm]
    exact hi
  · rw [lineDeriv_zero_of_not_lineDifferentiableAt hd,norm_zero]
    exact hB

end WP.V5.Spectral.PlanarCutoffs.TimeOne
