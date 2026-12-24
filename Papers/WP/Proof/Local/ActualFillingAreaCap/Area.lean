import Papers.WP.Proof.Geometry.ActualCutFillingCarrier.Source
import Papers.WP.Proof.Critical.ActualNonsimpleSupport.Area

/-! ANY literal source-cut FullFilling component has actual area <=4ell.
The independent auxiliary-container leaf is NOT extended: actual minimum
and true region area-image identities perform the new identification. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.FillingAreaCap
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift WP.V5.Stage1.PrimitiveNetwork
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

/-- Whole area bound for the SAME actual source piece and primitive.
Ambient nonsimplicity/minimum and all physical identifications are OWN
outputs, not supplied as a budget assumption. Closed/empty-cut is included. -/
theorem sourcePiece_fullFilling_area_le
    {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} Psi}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (l:SL2Lift (sourceDeck B.surface))
    (F:Finset (Classes.Primitive l.group))
    (hs:let :=source_lift_free B.surface l
      ∀a∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
        (Ico 0 (Classes.length l.group a)))
    (hd:let :=source_lift_free B.surface l
      ∀a∈F,∀b∈F,a≠b→Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
    (z:ℍ) (hz:z∈cutOpen l.group F) :
    let :=source_lift_discrete B.surface l
    let :=source_lift_free B.surface l
    let Q:=IntrinsicBoundary.intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd
    let S:=sourcePiece B hc l Q
    ∀alpha:S.model.curves.Primitive,FullFilling S.model S.boundary alpha→
      S.model.surface.area univ≤ENNReal.ofReal (4*S.model.curves.length alpha) :=by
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
  obtain ⟨hNS,_hI,hMin⟩:=WP.V5.CutFillingCarrier.sourcePiece_fullFilling_carrier W0 B hc h l F hs hd z hz alpha hFill
  let gamma:=S.primitiveProjection alpha
  let M:=actualNonsimpleSupport B hc l gamma hNS
  have hImage:M.piece.point '' intrinsicInterior M.piece.model=S.point '' intrinsicInterior S.model:=by
    apply Subset.antisymm
    · apply M.minimal S RS BS
      intro delta hd0
      have he:delta=gamma:=Finset.mem_singleton.mp hd0
      subst delta
      exact hMin.1
    · exact hMin.2 M.piece M.region M.boundary (M.contains gamma (Finset.mem_singleton_self gamma))
  have hArea:M.piece.model.surface.area univ=S.model.surface.area univ:=
    M.region.area_image.symm.trans ((congrArg B.surface.area hImage).trans RS.area_image)
  have hBound:=WP.V5.Stage1.NonsimpleArea.actualNonsimpleSupport_area_le B hc l gamma hNS
  rw [hArea] at hBound
  simpa only [gamma,S.length_preserved alpha] using hBound

end WP.V5.FillingAreaCap
