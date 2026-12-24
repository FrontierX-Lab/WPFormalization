import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledLocality
import Papers.WP.Proof.Geometry.ActualFilledNormal.NativeFilledClassBorel

/-! Measurable source readouts for the same actual marked finite and native
infinite surfaces, reduced to the old-point polygonal distance identification. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot GraftRealizationProposal InfiniteGraftBorel
open FiniteMarkedBorel InfiniteAreaClassLaw WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.MeasuredGeometry WP.V5.Stage1
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal

local instance sourceLiftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance sourceLiftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

/-- The actual filled finite WP and infinite BC class maps both follow from
the same reverse distance identification, with no extra source premise. -/
theorem measurable_actual_filled_source_classes_of_polygon_reverse
    (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (R : SupportedRealizations) (anchors : ℕ → ℍ)
    (hReverse : ∀ (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (z w : ℍ),
      groupCountablePolygonCost Γ l anchors z w ≤ intrinsicEDist (groupActualWeight l.group)
        (oldCompactProjection Γ l z) (oldCompactProjection Γ l w)) :
    Measurable (fun q : StrictMarkedCode => toProperGHP (finiteMarkedFilledPointed F q)) ∧
      Measurable (fun d : SupportedSeed => toProperGHP (nativeFilledPointed R d)) := by
  have h := measurable_groupFilledAt_I_of_polygon_reverse anchors hReverse
  refine ⟨?_,?_⟩
  · exact measurable_groupFilledAt_of_normalized C h (markedGroup F) (measurable_markedGroup F)
      (finiteMarkedLift F) (developedPoint F) (measurable_developedPoint F)
  · exact measurable_groupFilledAt_of_normalized C h (seedNativeGroup R)
      (measurable_actualGroup_family (fun d : SupportedSeed => d.val) measurable_subtype_coe R)
      (seedNativeLift R) (fun d => seedPoint d.val) (measurable_seedPoint.comp measurable_subtype_coe)

end WP.V5.Brownian.BC.WPQStarClassCoupling
