import Papers.WP.Proof.Geometry.ProperSupportReconstruction.MeasuredEmbedding
import Papers.WP.Proof.Geometry.ProperMeasuredZero.Restrictions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped NNReal Topology Classical
namespace WP.V5.MeasuredGeometry.ProperGPSupport

/-- The actual support-carrier ball embeds in the original ambient ball,
with FULL restricted measure pushforward. It need not cover null geometry. -/
def supportBallInclusion (X : ProperPointedMeasured) (r : ℝ≥0)
    (a : closedBall (supportCarrier X).root (r : ℝ)) : closedBall X.root (r : ℝ) :=
  ⟨a.val.val,a.property⟩

 theorem supportBallInclusion_isometry (X : ProperPointedMeasured) (r : ℝ≥0) :
    Isometry (supportBallInclusion X r) := fun _ _ => rfl

 theorem supportBallInclusion_measure (X : ProperPointedMeasured) (r : ℝ≥0) :
    (closedBallSpace (supportCarrier X).toPointedMeasured r).measure.map (supportBallInclusion X r) =
      (closedBallSpace X.toPointedMeasured r).measure := by
  let S : Set X := X.measure.support ∪ {X.root}
  let rootS : S := ⟨X.root,Or.inr rfl⟩
  let A := closedBall rootS (r : ℝ)
  let f : A → closedBall X.root (r : ℝ) := supportBallInclusion X r
  change ((X.measure.comap (Subtype.val : S → X)).comap (Subtype.val : A → S)).map f =
    X.measure.comap (Subtype.val : closedBall X.root (r : ℝ) → X)
  apply (MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet).map_injective
  have hf : Measurable f := (supportBallInclusion_isometry X r).continuous.measurable
  rw [Measure.map_map measurable_subtype_coe hf]
  have hc : (Subtype.val : closedBall X.root (r : ℝ) → X) ∘ f =
      (Subtype.val : S → X) ∘ (Subtype.val : A → S) := rfl
  rw [hc, ← Measure.map_map measurable_subtype_coe measurable_subtype_coe,
    map_comap_subtype_coe isClosed_closedBall.measurableSet,
    map_comap_subtype_coe isClosed_closedBall.measurableSet]
  have hpre : (Subtype.val : S → X) ⁻¹' closedBall X.root (r : ℝ) = closedBall rootS (r : ℝ) := rfl
  rw [← hpre, ← Measure.restrict_map measurable_subtype_coe isClosed_closedBall.measurableSet]
  have hmap := supportCarrier_measure_map X
  change (X.measure.comap (Subtype.val : S → X)).map Subtype.val = X.measure at hmap
  rw [hmap]

 theorem support_ball_comparison (X : ProperPointedMeasured) (r : ℝ≥0) :
    RootedSupportIsometry (closedBallSpace (supportCarrier X).toPointedMeasured r)
      (closedBallSpace X.toPointedMeasured r) := by
  exact support_isometry_of_measured_embedding
    ((supportCarrier X).closedBall r).toProper (X.closedBall r).toProper
    (supportBallInclusion X r) (supportBallInclusion_isometry X r) rfl
    (supportBallInclusion_measure X r)

 theorem support_isometry_closedBall (X Y : ProperPointedMeasured)
    (h : RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured) (r : ℝ≥0) :
    RootedSupportIsometry (closedBallSpace X.toPointedMeasured r)
      (closedBallSpace Y.toPointedMeasured r) := by
  have hm : RootedMeasuredIsometry (supportCarrier X).toPointedMeasured
      (supportCarrier Y).toPointedMeasured := (supportCarrier_measured_iff X Y).mpr h
  obtain ⟨e,he,hmu⟩ := ProperZero.measured_closedBall hm r
  have hmid := support_isometry_of_measured_embedding
    ((supportCarrier X).closedBall r).toProper ((supportCarrier Y).closedBall r).toProper
    e e.isometry he hmu
  exact ProperZero.support_trans (ProperZero.support_symm (support_ball_comparison X r))
    (ProperZero.support_trans hmid (support_ball_comparison Y r))

end WP.V5.MeasuredGeometry.ProperGPSupport
