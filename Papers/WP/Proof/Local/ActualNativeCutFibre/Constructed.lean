import Papers.WP.Proof.Local.ActualNativeCutFibre.Reference
import Papers.WP.Proof.Local.SupportCreator.Images
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Support
import Papers.WP.Proof.Critical.ActualRecording.SupportCompletion

/-! A real source consumer: every original nonannular word cluster has a
constructed actual native finite-cut core whose FULL signed fibre equals the
original physical carrier fibre. Neither same-image nor core/fibre identity
is added as a source field: actual minimality produces the image dictionary. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.ActualCutFibre
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries
open WP.V5.Local.FilledComponent WP.V5.Local.NativeCoreDeck WP.V5.Local.SupportCosets
open WP.V5.Stage1 WP.V5.Stage1.FinitePrimitive WP.V5.Stage1.PositiveTupleSplit
open WP.V5.ActualSignedFibre WP.V5.SupportCreator
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.IntrinsicBoundary

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
  (l : SL2Lift (sourceDeck B.surface)) (s : SupportCluster B hc h W D)
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
local notation "T" => clusterCurves B hc h W D s.val
local notation "hn" => clusterCurves_nonempty B hc h W D s.val
local notation "N" => catalogueNetwork B hc l T
local instance : PreconnectedSpace (N).support :=
  catalogueNetwork_preconnected B hc l T (clusterCurves_preconnected B hc h W D s.val)
local notation "z" => catalogueBasepoint B T hn
local notation "hz" => catalogueBasepoint_mem B T hn
local notation "hN" => catalogueNetwork_support B hc l T
local notation "F" => CorePI1.actualBoundaryCut B hc l T z hz N hN s.property
local notation "hsF" => CorePI1.actualBoundaryCut_simple B hc l T z hz N hN s.property
local notation "hdF" => CorePI1.actualBoundaryCut_disjoint B hc l T z hz N hN s.property
local notation "hzF" => CorePI1.actualBoundaryCut_point B hc l T z hz N hN s.property
local notation "HF" => CoherentLift.source_lift_finite_area B.surface hc l
local notation "PF" => intrinsicPiece l.group F z hzF HF hsF hdF
local notation "QF" => IntrinsicULift.sourcePiece B hc l PF

/-- The actual constructed completion has the SAME whole physical Y for
ANY normal qualitative creator SP. This uses genuine minimality, then the
literal original finite-cut RECORD identity, not a weak same-image axiom. -/
theorem constructed_cluster_source_image :
    (QF).point '' intrinsicInterior (QF).model=filledInterior B hc h W D SP s := by
  exact supportingPieceData_image_eq B T
    (CoreAmbientCut.actualSupportingPieceData B hc l T z hz N hN s.property)
    (clusterSupport B hc h W D SP s.val s.property)

/-- The complete native full-word-hull fibre of this actually constructed
support is the original SAME-Y source I_f, for every radius/order/real test.
No complete-cover area assumption, WP integral, cut-orbit map, slot pattern,
budget, desired fibre identity or integrability field is added. -/
theorem constructed_cluster_signed_fibre (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ) :
    ∃ hCoreF : (PF).model.surface.domain=CoreCover.coreDomain (sourceDeck (PF).model.surface),
      signedFibre (nativeCore l.group HF F hsF hdF z hzF
        (actual_regularity (sourceGroup B.surface h) l F z HF hsF hdF hzF) hCoreF) R j f=
        carrierFrameIntegral B hc h SP W D s R j f := by
  obtain ⟨hzR,hsR,hdR,_hgroup,_hregular,_hcore⟩ := exists_reference_native_source B hc h W D SP l s
  exact actual_source_fibre_eq_carrier B hc h W D SP l s hzR hsR hdR F hsF hdF z hzF
    (constructed_cluster_source_image B hc h W D SP l s) R j f

end WP.V5.ActualCutFibre
