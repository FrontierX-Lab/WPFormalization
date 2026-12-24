import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRadialFromGPLaws

/-! The continuous radial profile of the genuine Brownian plane paths
with their natural area, as a Borel probability-law readout. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open MeasureTheory Set Metric WP.V5.MeasuredGeometry
open scoped ENNReal NNReal Topology

namespace WP.V5.Brownian

open TangentCoding

/-- The precise part of Le Gall's Proposition 1 used in Corollary 21.2,
on the actual coded Brownian plane. -/
def PlaneRadialAbsoluteContinuity (w : NonnegativeProperPlanePaths) : Prop :=
  let Y := labelledPlane w.val
  (Y.measure.map (fun x : Y => dist x Y.root)) ≪ (volume : Measure ℝ)

/-- Le Gall's almost sure radial absolute continuity gives a Borel
continuous-function readout on the same probability source. -/
theorem exists_measurable_planeRadialProfile
    (μ : ProbabilityMeasure NonnegativeProperPlanePaths)
    (hAC : ∀ᵐ w ∂μ.toMeasure, PlaneRadialAbsoluteContinuity w) :
    ∃ (G : Set NonnegativeProperPlanePaths) (_hG : MeasurableSet G),
      μ.toMeasure Gᶜ = 0 ∧ (∀ w ∈ G, PlaneRadialAbsoluteContinuity w) ∧
      ∃ F : NonnegativeProperPlanePaths → C(ℝ≥0,ℝ), Measurable F ∧
        ∀ w ∈ G, ∀ r : ℝ≥0, F w r = (planeClosedBallArea w r).toReal := by
  classical
  obtain ⟨Z,hSub,hZ,hNull⟩ := exists_measurable_superset_of_null (ae_iff.mp hAC)
  let G := Zᶜ
  have hG : MeasurableSet G := hZ.compl
  have hGood (w : NonnegativeProperPlanePaths) (hw : w ∈ G) :
      PlaneRadialAbsoluteContinuity w := by
    by_contra! hb
    exact hw (hSub hb)
  let F (w : NonnegativeProperPlanePaths) : C(ℝ≥0,ℝ) :=
    if h : w ∈ G then properLimitAreaProfile (labelledPlane w.val)
      (labelledPlane_null_sphere_of_radial_absCont w.val (hGood w h))
    else 0
  have hV (w : NonnegativeProperPlanePaths) (hw : w ∈ G) (r : ℝ≥0) :
      F w r = (planeClosedBallArea w r).toReal := by
    rw [show F w = _ from dite_eq_left hw]
    rfl
  have hMeas : Measurable F := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro r
    let f (w : NonnegativeProperPlanePaths) := (planeClosedBallArea w r).toReal
    have hf : Measurable f := ENNReal.measurable_toReal.comp
      (Measurable.of_uncurry_right (f := planeClosedBallArea) measurable_planeClosedBallArea)
    have he : (fun w => F w r) = G.indicator f := by
      funext w
      by_cases hw : w ∈ G
      · rw [indicator_of_mem hw]
        exact hV w hw r
      · rw [indicator_of_notMem hw,show F w = 0 from dite_eq_right hw]
        rfl
    rw [he]
    exact hf.indicator hG
  refine ⟨G,hG,?_,hGood,F,hMeas,hV⟩
  simpa only [G,compl_compl] using hNull

/-- The restriction to a full Borel subset preserves the original
plane path law exactly. -/
theorem probability_plane_on_full_borel_support
    (μ : ProbabilityMeasure NonnegativeProperPlanePaths)
    (G : Set NonnegativeProperPlanePaths) (hG : MeasurableSet G)
    (hNull : μ.toMeasure Gᶜ = 0) :
    ∃ Q : ProbabilityMeasure G, Q.toMeasure = μ.toMeasure.comap Subtype.val ∧
      Q.map Subtype.val = μ := by
  have hm : ((μ.toMeasure.comap (Subtype.val : G → NonnegativeProperPlanePaths)).map Subtype.val) =
      μ.toMeasure := by
    rw [map_comap_subtype_coe hG]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hNull)
  have hQ : IsProbabilityMeasure (μ.toMeasure.comap (Subtype.val : G → NonnegativeProperPlanePaths)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp (by
      rw [hm]
      infer_instance)
  exact ⟨⟨_,hQ⟩,rfl,Subtype.ext hm⟩

end WP.V5.Brownian
