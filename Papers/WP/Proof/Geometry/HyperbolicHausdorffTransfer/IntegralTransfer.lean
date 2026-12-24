import Papers.WP.Proof.Geometry.HyperbolicHausdorffTransfer.WeightedComparison
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Topology UpperHalfPlane
open scoped ENNReal
namespace WP.V5.Stage1.HyperbolicH1

/-- The EXACT measure inequality, with coefficient one and no finiteness
or support restriction. It is derived, never stored as a Source field. -/
theorem weightedCoordinateH1_le:
    weightedCoordinateH1≤(Measure.hausdorffMeasure 1:Measure ℍ):=
  Measure.le_iff.mpr weightedCoordinateH1_le_hyperbolicH1

/-- Pulling Euclidean H1 back through the original coordinate embedding
commutes with a Borel set integral; no SFinite(H1 plane) is presumed. -/
theorem coordinate_setLIntegral (g:ℂ → ℝ≥0∞) (S:Set ℍ):
    (∫⁻z in S,g (z:ℂ) ∂coordinateH1)=
      ∫⁻w in UpperHalfPlane.coe '' S,g w ∂(Measure.hausdorffMeasure 1:Measure ℂ):=by
  have hp:MeasurePreserving UpperHalfPlane.coe coordinateH1
      ((Measure.hausdorffMeasure 1:Measure ℂ).restrict (range UpperHalfPlane.coe)):=
    ⟨UpperHalfPlane.measurable_coe,UpperHalfPlane.measurableEmbedding_coe.map_comap _⟩
  have h:=hp.setLIntegral_comp_emb UpperHalfPlane.measurableEmbedding_coe g S
  rw [Measure.restrict_restrict' UpperHalfPlane.measurableEmbedding_coe.measurableSet_range,
    inter_eq_self_of_subset_left (image_subset_range _ _)] at h
  exact h

/-- The precise NONNEGATIVE weighted-H1 bound needed by the actual
compact-test calibration: Euclidean reciprocal-height boundary mass is
bounded by the same test against true hyperbolic H1, coefficient ONE. -/
theorem weighted_euclidean_lintegral_le_hyperbolic
    (S:Set ℍ) (hS:MeasurableSet S) (f:ℂ → ℝ≥0∞) (hf:Measurable f):
    (∫⁻w in UpperHalfPlane.coe '' S,f w*ENNReal.ofReal (1/w.im)
      ∂(Measure.hausdorffMeasure 1:Measure ℂ))≤
    ∫⁻z in S,f (z:ℂ) ∂(Measure.hausdorffMeasure 1:Measure ℍ):=by
  rw [←coordinate_setLIntegral (fun w=>f w*ENNReal.ofReal (1/w.im)) S]
  have hw:Measurable (fun z:ℍ=>ENNReal.ofReal (1/z.im)):=by fun_prop
  have hfc:Measurable (fun z:ℍ=>f (z:ℂ)):=hf.comp UpperHalfPlane.measurable_coe
  have he:=setLIntegral_withDensity_eq_setLIntegral_mul coordinateH1 hw hfc hS
  change (∫⁻z in S,f (z:ℂ)*ENNReal.ofReal (1/z.im) ∂coordinateH1)≤_
  simp only [Pi.mul_apply,mul_comm] at he
  rw [←he]
  exact lintegral_mono' (Measure.restrict_mono le_rfl weightedCoordinateH1_le) le_rfl

end WP.V5.Stage1.HyperbolicH1
