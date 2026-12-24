import Papers.WP.Proof.Geometry.ActualCutFillingCarrier.Source
import Papers.WP.Proof.Local.SingletonFilling.Catalogue
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Perimeter
import Papers.WP.Proof.Local.SupportConjugation.Countable

/-! ONE actual original support creator, before ALL cuts/curves/tests.
A FullFilling primitive in ANY genuine component makes that component's
physical image an ORIGINAL CarrierImage. No arbitrary-star surjectivity
or new counting/expectation conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.CutFillingCarrier
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift WP.V5.Stage1.CarrierSourceExistence
open WP.V5.Stage1.PrimitiveNetwork WP.V5.Stage1.FinitePrimitive
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

/-- The unchanged source component has a genuine original carrier label
whenever it contains a FullFilling primitive. The ONE support creator is
constructed before every finite cut and primitive, without a result field. -/
theorem exists_sourcePiece_fullFilling_carrier_images
    {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} Psi}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (l:SL2Lift (sourceDeck B.surface)) :
    ∃SP:SupportingPieceClassics B hc,
    ∀(F:Finset (Classes.Primitive l.group))
      (hs:let :=source_lift_free B.surface l
        ∀a∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
          (Ico 0 (Classes.length l.group a)))
      (hd:let :=source_lift_free B.surface l
        ∀a∈F,∀b∈F,a≠b→Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
      (z:ℍ) (hz:z∈cutOpen l.group F),
    let :=source_lift_discrete B.surface l
    let :=source_lift_free B.surface l
    let Q:=IntrinsicBoundary.intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd
    let S:=sourcePiece B hc l Q
    ∀alpha:S.model.curves.Primitive,FullFilling S.model S.boundary alpha→
      ∃Y:CarrierImage B hc SP,Y.val=S.point '' intrinsicInterior S.model :=by
  let SP:=originalSupportingPieces B hc l
  refine ⟨SP,?_⟩
  intro F hs hd z hz
  let :=source_lift_discrete B.surface l
  let :=source_lift_free B.surface l
  dsimp only
  intro alpha hFill
  let Q:=IntrinsicBoundary.intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd
  let S:=sourcePiece B hc l Q
  let RS:=sourcePiece_region B hc l Q
    (RegionCompletion.intrinsicRegionData l.group F z hz hs hd (source_lift_finite_area B.surface hc l))
  let BS:=sourcePiece_boundaryData B hc l Q
    (IntrinsicBoundary.intrinsicBoundaryData l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)
  obtain ⟨hNS,_hI,hMin⟩:=sourcePiece_fullFilling_carrier W0 B hc h l F hs hd z hz alpha hFill
  let gamma:=S.primitiveProjection alpha
  let M:=actualNonsimpleSupport B hc l gamma hNS
  have hEq:M.piece.point '' intrinsicInterior M.piece.model=S.point '' intrinsicInterior S.model:=by
    apply Subset.antisymm
    · apply M.minimal S RS BS
      intro delta hd0
      have he:delta=gamma:=Finset.mem_singleton.mp hd0
      subst delta
      exact hMin.1
    · exact hMin.2 M.piece M.region M.boundary (M.contains gamma (Finset.mem_singleton_self gamma))
  have hMem:S.point '' intrinsicInterior S.model∈filledImages B hc SP {gamma}:=
    (WP.V5.SingletonFilling.singleton_filled_images_iff B hc h SP l gamma _).mpr ⟨hNS,hEq⟩
  exact ⟨⟨S.point '' intrinsicInterior S.model,⟨{gamma},hMem⟩⟩,rfl⟩

end WP.V5.CutFillingCarrier
