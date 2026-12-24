import Papers.WP.Proof.Spectral.Funnel.WaistFillingComplement.Topology
import Papers.WP.Proof.Geometry.ActualPantsSupportIdentification.NonwaistFilling

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v
namespace WP.V5.Spectral.WaistComplement
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.PantsCluster
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.Critical.PantsCluster WP.V5.Local WP.V5.Local.Joint

lemma actual_pants_waist_not_fullFilling (hfixed : FixedOpenPantsPi1Target)
    (B : BorderedGeometry.{u,v}) (R : BoundaryRealization B) (hp : HasPantsTopology B)
    (hb : B.boundaries=1) (j : Fin B.boundaries) : ¬FullFilling B R (R.curve j) := by
  obtain ⟨e,he⟩ := hp
  exact actual_waist_not_fullFilling hfixed ⟨B,e,he,R,hb,j⟩

/-- Full classification on the SAME actual supporting piece. The forward
waist exclusion is newly proved; the reverse direction consumes the genuine
singleton-support/completion proof. No pi1-surjection/filling field is added. -/
theorem actual_pants_fullFilling_iff_nonwaist (hfixed : FixedOpenPantsPi1Target)
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface))
    (P : IntrinsicPiece B) (DP : IntrinsicRegionData B P) (BD : IntrinsicBoundaryData B P)
    (hp : HasPantsTopology P.model) (hb : P.model.boundaries=1)
    (BC : PrimitiveBoundaryClassics P.model P.boundary)
    (LS : BorderedLoopStraighteningClassics P.model P.boundary)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (PP : BorderedPeripheralClassics P.model P.boundary)
    (gamma : P.model.curves.Primitive) (j : Fin P.model.boundaries) :
    FullFilling P.model P.boundary gamma ↔ gamma≠P.boundary.curve j := by
  constructor
  · intro hfill heq
    subst gamma
    exact actual_pants_waist_not_fullFilling hfixed P.model P.boundary hp hb j hfill
  · exact WP.V5.Stage1.PantsSupport.actual_pants_nonwaist_fullFilling
      B hc l P DP BD hp hb BC LS J PC PP gamma j

end WP.V5.Spectral.WaistComplement
