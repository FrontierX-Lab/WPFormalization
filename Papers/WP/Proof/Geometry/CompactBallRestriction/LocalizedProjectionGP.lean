import Papers.WP.Proof.Geometry.CompactBallRestriction.ProperGP
import Papers.WP.Proof.Geometry.RootedGPProjectionTransport

/-! The GP cost of original balls can be estimated by a projection of
their nearby finite mass. The ambient proper spaces may have infinite
total mass. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace WP.V5.MeasuredGeometry.CompactBallRestriction

private def restrictProperArea (X : ProperPointedMeasured) (S : Set X) : ProperPointedMeasured :=
  { X with measure := X.measure.restrict S, locallyFinite := inferInstance }

private theorem closedBallSpace_restrictProperArea (X : ProperPointedMeasured)
    (S : Set X) (r : ℝ≥0) (hs : closedBall X.root (r : ℝ) ⊆ S) :
    closedBallSpace (restrictProperArea X S).toPointedMeasured r = closedBallSpace X.toPointedMeasured r := by
  let F := closedBall X.root (r : ℝ)
  let j : F → X := Subtype.val
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
  have hM : (X.measure.restrict S).comap j = X.measure.comap j := by
    apply hj.map_injective
    change ((X.measure.restrict S).comap (Subtype.val : F → X)).map Subtype.val =
      (X.measure.comap (Subtype.val : F → X)).map Subtype.val
    have hF : MeasurableSet F := isClosed_closedBall.measurableSet
    rw [map_comap_subtype_coe hF,map_comap_subtype_coe hF,
      Measure.restrict_restrict hF,inter_eq_left.mpr hs]
  unfold closedBallSpace
  congr 1

/-- Fix an outer cutoff in the target that retains all points of the raw
ball together with their projected points. Only the bad transport to this
outer cutoff is needed, and the radial shell accounts for the final restriction. -/
theorem compactGP_ball_le_localized_projection
    (X Y : ProperPointedMeasured) (f : Y → X) (hf : Isometry f) (hfRoot : f Y.root = X.root)
    (T : X → Y) (hT : Measurable T) (hProj : X.measure.map T = Y.measure)
    (r R : ℝ≥0) (hrR : r ≤ R)
    (hCover : closedBall X.root (r : ℝ) ⊆ T ⁻¹' closedBall Y.root (R : ℝ))
    (δ : ℝ) (hδ : 0 < δ)
    (hBad : X.measure {x | δ/2 < dist x (f (T x)) ∧ T x ∈ closedBall Y.root (R : ℝ)} ≤ ENNReal.ofReal (δ/2)) :
    compactGP ((X.closedBall r).toPointedMeasured) ((Y.closedBall r).toPointedMeasured) ≤
      2*δ + (Y.measure (radialShell Y.root r δ)).toReal := by
  let E := closedBall Y.root (R : ℝ)
  let D := T ⁻¹' E
  let X' := restrictProperArea X D
  let Y' := restrictProperArea Y E
  have hE : MeasurableSet E := isClosed_closedBall.measurableSet
  have hProj' : X'.measure.map T = Y'.measure := by
    change (X.measure.restrict (T ⁻¹' E)).map T = Y.measure.restrict E
    rw [← Measure.restrict_map hT hE,hProj]
  let _ : IsFiniteMeasure Y'.measure := ⟨by
    change Y.measure.restrict E univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall Y.root (R : ℝ)).measure_lt_top⟩
  let _ : IsFiniteMeasure X'.measure := by
    apply (Measure.isFiniteMeasure_map_iff hT.aemeasurable).mp
    rw [hProj']
    infer_instance
  have hBad' : X'.measure {x | δ/2 < dist x (f (T x))} ≤ ENNReal.ofReal (δ/2) := by
    let V : Set X := {x | δ/2 < dist x (f (T x))}
    have hV : MeasurableSet V :=
      measurableSet_lt measurable_const (measurable_id.dist (hf.continuous.measurable.comp hT))
    change (X.measure.restrict D) V ≤ _
    rw [Measure.restrict_apply hV]
    exact hBad
  have hC := rooted_gp_le_of_finite_projection X'.toPointedMeasured Y'.toPointedMeasured
    f hf hfRoot T hT hProj' (δ/2) (by positivity) hBad'
  have hBall := compactGP_ball_le_of_compactGP_lt X' Y' r δ hδ
    (hC.trans_lt (half_lt_self hδ))
  change compactGP (closedBallSpace X'.toPointedMeasured r) (closedBallSpace Y'.toPointedMeasured r) ≤ _ at hBall
  rw [show X' = restrictProperArea X D from rfl, show Y' = restrictProperArea Y E from rfl,
    closedBallSpace_restrictProperArea X D r hCover,
    closedBallSpace_restrictProperArea Y E r (closedBall_subset_closedBall (show (r:ℝ) ≤ R from hrR))] at hBall
  have hFiniteShell : Y.measure (radialShell Y.root r δ) ≠ ⊤ := ne_top_of_le_ne_top
    (isCompact_closedBall Y.root ((r : ℝ)+2*δ)).measure_lt_top.ne (measure_mono sdiff_subset)
  exact hBall.trans (add_le_add_right (ENNReal.toReal_mono hFiniteShell (Measure.restrict_le_self _)) _)

end WP.V5.MeasuredGeometry.CompactBallRestriction
