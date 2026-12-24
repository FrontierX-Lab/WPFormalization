import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourLabelWeakTransfer
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBrownianPlanePublishedLifetime

/-! The original joint raw BC Theorem 24 input follows from the joint
continuous limit of the same height and interpolated signed labels. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology unitInterval

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common WP.V5.Brownian.TangentCoding WP.V5.Brownian.AnalyticClosure
open RawOrdinaryContour

local instance : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
local instance : BorelSpace C(I, ℝ) := ⟨rfl⟩

/-- The original raw coding theorem with the paper's two scale constants
is reduced to joint convergence of the actual two continuous paths. -/
theorem actual_OriginalBC24RawCodingLimit_of_continuous_labels
    (hJoint : Tendsto (fun n : ℕ => (strictFiniteBCTreeProbability (n + 1) (Nat.succ_pos n)).map
      (fun t => (finiteNormalizedContourHeight t.val, continuousActualOrdinaryLabelPath (n + 1) t)))
      atTop (𝓝 (normalizedFiniteSnakeLaw.map (fun w =>
        ((originalBCContourHeightScale • w.1).comp contourIntervalInclusion,
          ((2 * cWP) • w.2).comp contourIntervalInclusion))))) : OriginalBC24RawCodingLimit := by
  let F (w : LifetimeLabelPaths) : C(I, ℝ) × C(I, ℝ) :=
    ((originalBCContourHeightScale • w.1).comp contourIntervalInclusion,
      ((2 * cWP) • w.2).comp contourIntervalInclusion)
  let G (p : C(I, ℝ) × C(I, ℝ)) : OriginalRawCodingObservation := (p.1, ofContinuous p.2)
  have hF : Measurable F := by
    have hComp : Continuous (fun g : C(ℝ, ℝ) => g.comp contourIntervalInclusion) :=
      ContinuousMap.continuous_precomp contourIntervalInclusion
    have hE : Continuous (fun w : LifetimeLabelPaths => originalBCContourHeightScale • w.1) :=
      (continuous_const_smul _).comp continuous_fst
    have hZ : Continuous (fun w : LifetimeLabelPaths => (2 * cWP) • w.2) :=
      (continuous_const_smul _).comp continuous_snd
    exact ((hComp.comp hE).prodMk (hComp.comp hZ)).measurable
  have hG : Measurable G :=
    (continuous_fst.prodMk (continuous_ofContinuous.comp continuous_snd)).measurable
  have hEq : (normalizedFiniteSnakeLaw.map F).map G =
      normalizedFiniteSnakeLaw.map (originalRawCodingLimit
        (fun w : LifetimeLabelPaths => originalBCContourHeightScale • w.1)
        (fun w => (2 * cWP) • w.2)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hG hF]
    rfl
  have h := actual_rawCoding_weak_of_interpolated_height_label _ hJoint
  change Tendsto _ atTop (𝓝 ((normalizedFiniteSnakeLaw.map F).map G)) at h
  rw [hEq] at h
  exact h

end WP.V5.Brownian.BC.WPQStarClassCoupling
