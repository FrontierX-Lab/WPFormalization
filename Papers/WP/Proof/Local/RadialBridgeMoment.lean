import Papers.WP.Proof.Local.RadialGaussianEnvelope
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ExcursionRadialGaussian

/-! The original radial bridge has an integrable inverse square-root moment. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped Topology ENNReal NNReal unitInterval

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open WithLp WP.V5.Brownian.TangentCoding

theorem bridge_invRoot_bound {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    invRoot (x * (1-x)) ≤ invRoot x + invRoot (1-x) := by
  have ha := hx.1
  have hb := sub_pos.mpr hx.2
  have he : 1 ≤ Real.sqrt x + Real.sqrt (1-x) := by
    have ha' := Real.le_sqrt_of_sq_le (show x ^ 2 ≤ x by nlinarith)
    have hb' := Real.le_sqrt_of_sq_le (show (1-x) ^ 2 ≤ 1-x by nlinarith)
    linarith
  unfold invRoot
  rw [abs_of_pos (mul_pos ha hb), abs_of_pos ha, abs_of_pos hb, Real.sqrt_mul ha.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  linarith

theorem clock_integral_invRoot : (∫⁻ t : I, invRoot t) ≠ ∞ := by
  have he : (∫⁻ t : I, invRoot t) = ∫⁻ x in Icc (0 : ℝ) 1, invRoot x := by
    rw [← unitInterval.measurePreserving_coe.map_eq, lintegral_map measurable_invRoot
      unitInterval.measurePreserving_coe.measurable]
  rw [he]
  exact ne_top_of_le_ne_top invRootCost_finite
    (lintegral_mono_set (Icc_subset_Icc (by norm_num) le_rfl))

theorem excursion_invRoot_bound (t : I) (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ e, invRoot (e (t : ℝ)) ∂normalizedExcursionRadialBridgeLaw.toMeasure) ≤
      1 + (invRoot t + invRoot (1 - (t : ℝ))) * invRootCost := by
  let v := ((t : ℝ) * (1 - (t : ℝ))).toNNReal
  have hv : 0 < v := Real.toNNReal_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2))
  let g (w : Fin 3 → ℝ) := ‖(toLp 2 w : EuclideanSpace ℝ (Fin 3))‖
  have hg : Measurable g := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).norm.measurable
  let P := Measure.pi (fun _ : Fin 3 => gaussianReal 0 v)
  have hm : MeasurePreserving (Function.eval (0 : Fin 3)) P (gaussianReal 0 v) :=
    measurePreserving_eval _ _
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv.ne'
  have h0 : ∀ᵐ w ∂P, w 0 ≠ 0 := hm.quasiMeasurePreserving.ae (Measure.ae_ne _ _)
  rw [← lintegral_map measurable_invRoot (ContinuousMap.measurable_eval (t : ℝ)),
    normalizedExcursionRadialBridgeLaw_eval_gaussianNorm _ t.property,
    lintegral_map measurable_invRoot hg]
  calc
    _ ≤ ∫⁻ w, invRoot (w 0) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [h0] with w hw
      apply invRoot_anti (abs_pos.mpr hw)
      have h := PiLp.norm_apply_le (toLp 2 w : EuclideanSpace ℝ (Fin 3)) (0 : Fin 3)
      simpa only [g, abs_norm, Real.norm_eq_abs, ofLp_toLp] using h
    _ = ∫⁻ x, invRoot x ∂gaussianReal 0 v := by
      rw [← hm.map_eq, lintegral_map measurable_invRoot hm.measurable]
    _ ≤ _ := by
      refine (gaussian_invRoot_bound v hv).trans (add_le_add_right (mul_le_mul_left ?_ _) _)
      rw [show (v : ℝ) = _ from Real.coe_toNNReal _ (mul_pos ht.1 (sub_pos.mpr ht.2)).le]
      exact bridge_invRoot_bound ht

def headMajorant (t : I) : ℝ≥0∞ :=
  1 + (invRoot t + invRoot (1 - (t : ℝ))) * invRootCost

theorem headMajorant_finite : (∫⁻ t : I, headMajorant t) ≠ ∞ := by
  have hm : Measurable (fun t : I => invRoot t) := measurable_invRoot.comp measurable_subtype_coe
  have hc : (∫⁻ t : I, invRoot (1 - (t : ℝ))) = ∫⁻ t : I, invRoot t := by
    conv_rhs => rw [← unitInterval.measurePreserving_symm.map_eq]
    exact (lintegral_map hm unitInterval.measurePreserving_symm.measurable).symm
  unfold headMajorant
  have hr : Measurable (fun t : I => invRoot (1 - (t : ℝ))) :=
    measurable_invRoot.comp (measurable_const.sub measurable_subtype_coe)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
    lintegral_mul_const _ (f := fun t : I => invRoot t + invRoot (1 - (t : ℝ)))
      (hm.add hr), lintegral_add_left hm, hc]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
      ⟨clock_integral_invRoot, clock_integral_invRoot⟩) invRootCost_finite⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
