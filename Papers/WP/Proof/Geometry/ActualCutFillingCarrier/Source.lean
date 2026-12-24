import Papers.WP.Proof.Geometry.ActualCutFillingNonsimple.NoSimpleExtension
import Papers.WP.Proof.Geometry.ActualCutFillingMinimum.Minimum
import Papers.WP.Proof.Critical.PantsClusterEmbedding

/-! The actual original-universe sourcePiece: literal FullFilling
produces the SAME ambient nonsimple primitive and its physical minimum.
The computed native support only occurs inside the preceding OWN proofs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.CutFillingCarrier
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift WP.V5.Stage1.CarrierSourceExistence
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

/-- No nonsimplicity/interior/minimum conclusion is an input. All three
are derived for the unchanged actual original-source projection and piece. -/
theorem sourcePiece_fullFilling_carrier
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
      ¬SimpleTrace B (S.primitiveProjection alpha) ∧
      S.model.curves.trace alpha⊆intrinsicInterior S.model ∧
      MinimalCarrierImage B (S.primitiveProjection alpha) (S.point '' intrinsicInterior S.model) :=by
  let :=source_lift_discrete B.surface l
  let :=source_lift_free B.surface l
  dsimp only
  intro alpha hFill
  let Q:=IntrinsicBoundary.intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd
  let S:=sourcePiece B hc l Q
  have hn:=WP.V5.CutFillingNonsimple.fullFilling_ambient_nonsimple_and_interior W0 B hc h l F hs hd z hz
    alpha.down ((WP.V5.CutFillingLift.lift_fullFilling_iff Q.model Q.boundary alpha.down).mp hFill)
  have hNS:¬SimpleTrace B (S.primitiveProjection alpha):=by
    intro hsimp
    apply hn.2
    have hh:=(WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_simpleTrace_iff B hc l
      (S.primitiveProjection alpha)).mp hsimp
    have hp:(primitiveEquiv B.surface hc B.curves l) (S.primitiveProjection alpha)=Q.primitiveProjection alpha.down:=
      (primitiveEquiv B.surface hc B.curves l).apply_symm_apply _
    rw [hp] at hh
    exact hh
  have hInterior:S.model.curves.trace alpha⊆intrinsicInterior S.model:=
    (WP.V5.CutFillingLift.lift_trace_interior_iff Q.model alpha).mpr hn.1
  have hContain:B.curves.trace (S.primitiveProjection alpha)⊆S.point '' intrinsicInterior S.model:=
    WP.Critical.PantsCluster.intrinsicPiece_trace_subset_interior_image S alpha hInterior
  exact ⟨hNS,hInterior,WP.V5.CutFillingMinimum.cut_filling_minimal_carrier W0 B hc h l F hs hd z hz
    (S.primitiveProjection alpha) hNS alpha rfl hContain hFill⟩

end WP.V5.CutFillingCarrier
