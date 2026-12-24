import Papers.WP.Proof.External.BorderedGeodesicClassicalTarget
import Papers.WP.Proof.Geometry.SourceBorderedClassics.PrimitiveBoundary
import Papers.WP.Proof.Geometry.SourceBorderedClassics.SourceBorderedPeripheral
import Papers.WP.Proof.Geometry.CoherentSL.Chosen

/-! ONE exact Root-approved ordinary convex geodesic-boundary composition.
Martelli2013 Ch3 Thm1.13/Cor1.14, Ch4 Prop1.14/Cor1.16/Prop2.20;
Farb--Margalit v5 Prop1.3/1.4/1.6, Cor1.9, Prop1.10.
Approval: _out/v5-stage1/reviews/short-bordered-geodesic/approval.json.
This leaf supplies only the original generic BC/BLS/PP records; no pants,
carrier, packing, cut, recording, count, expectation or rate is an output. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.Geometry.Classical

/-- The original primitive boundary, straightening and peripheral fields on
the same actual convex source and its actual physical boundary catalogue. -/
theorem bordered_geodesic_classics :
    WP.V5.Proposals.BorderedGeodesic.GenericBorderedClassicalTarget.{u,v} := by
  intro B R h
  let l := WP.V5.Stage1.CoherentLift.chosenSourceLift B.surface
  exact ⟨WP.V5.Stage1.BorderedClassics.source_primitiveBoundaryClassics B R h,
    ⟨WP.V5.Stage1.BorderedClassics.source_borderedLoopStraightening B l R⟩,
    ⟨WP.V5.Stage1.BorderedClassics.source_borderedPeripheralClassics B l R h⟩⟩

end WP.Geometry.Classical
