import Papers.WP.Proof.Local.OriginalLabelTightness
import Papers.WP.Proof.Local.RecordedChildPublished
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCOriginalJointCodingOfContinuousLabels
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Joint coding on the actual angle-zero source, with both published
scales. The height input is discharged by the retained-child theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal unitInterval Topology

namespace WP.V5.Brownian.BC.SpatialTransfer
open Common OrdinaryOffspring WPQStarClassCoupling RawOrdinaryContour FiniteForestCoding
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.AnalyticClosure

local instance labelTestBorel : MeasurableSpace C(I, ℝ) := borel _
local instance labelTestSpace : BorelSpace C(I, ℝ) := ⟨rfl⟩

def originalJointPath (k : ℕ) (t : StrictFiniteTree 0) : C(I, ℝ) × C(I, ℝ) :=
  (finiteNormalizedContourHeight t.val,continuousActualOrdinaryLabelPath (k + 1) t)

theorem measurable_originalJointPath (k : ℕ) : Measurable (originalJointPath k) :=
  (measurable_finiteNormalizedContourHeight.comp measurable_subtype_coe).prodMk
    (measurable_continuousActualOrdinaryLabelPath _)

def originalJointLaw (k : ℕ) : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)) :=
  (strictFiniteBCTreeProbability (k + 1) (Nat.succ_pos k)).map (originalJointPath k)

def publishedJointLaw : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)) :=
  normalizedFiniteSnakeLaw.map (fun w =>
    ((originalBCContourHeightScale • w.1).comp contourIntervalInclusion,
      ((2 * cWP) • w.2).comp contourIntervalInclusion))

theorem joint_first_tight :
    IsTightMeasureSet (range fun k => ((originalJointLaw k).map Prod.fst : Measure C(I, ℝ))) := by
  apply (tight_range original_strict_contour_height_weak_limit).subset
  rintro _ ⟨n,rfl⟩
  refine ⟨n,?_⟩
  simp only [originalJointLaw,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_fst (measurable_originalJointPath n)]
  rfl

theorem joint_snd (k : ℕ) : (originalJointLaw k).map Prod.snd =
    (strictFiniteBCTreeProbability (k + 1) (Nat.succ_pos k)).map
      (continuousActualOrdinaryLabelPath (k + 1)) := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_map measurable_snd (measurable_originalJointPath k)

theorem original_coding_of_mesh_and_characteristics
    (hTail : spatialTail (fun k => strictFiniteBCTreeProbability (k + 1) (Nat.succ_pos k))
      (fun k => continuousActualOrdinaryLabelPath (k + 1)))
    (hEval : ∀ J : Finset I, ∀ t : EuclideanSpace ℝ (J ⊕ J),
      Tendsto (fun k => charFun
        ((originalJointLaw k).map (continuousPathJointEvaluationVector J) : Measure _) t)
        atTop (𝓝 (charFun
          (publishedJointLaw.map (continuousPathJointEvaluationVector J) : Measure _) t))) :
    OriginalBC24RawCodingLimit := by
  have h : ∀ J : Finset I, Tendsto
      (fun k => (originalJointLaw k).map (continuousPathJointEvaluationVector J))
      atTop (𝓝 (publishedJointLaw.map (continuousPathJointEvaluationVector J))) :=
    fun J => ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr (hEval J)
  have hS := label_start_tight originalJointLaw publishedJointLaw h
  have hC := label_center_tight _ _ (fun k =>
    measurable_continuousActualOrdinaryLabelPath (k + 1)) hTail
  have hL : IsTightMeasureSet
      (range fun k => ((originalJointLaw k).map Prod.snd : Measure C(I, ℝ))) := by
    apply restore_tight _ hS
    simp_rw [joint_snd]
    exact hC
  exact actual_OriginalBC24RawCodingLimit_of_continuous_labels
    (tendsto_pair_continuousPath_probabilityMeasure_of_jointEvalVector joint_first_tight hL h)

end WP.V5.Brownian.BC.SpatialTransfer
