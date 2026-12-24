import Papers.WP.Proof.Geometry.ActualFiniteCutCusp.Source
import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Piece
import Papers.WP.Proof.Spectral.Funnel.NativeCoreRouting.CrossUniverseFilling

/-! The actual unchanged sourcePiece is a literal ULift of its native
finite-cut geometry. FullFilling and the genuine interior/disjoint events
are transported through that WHOLE homeomorphism, retaining every slot. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.CutFillingLift
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Stage1.IntrinsicULift
open WP.V5.Spectral.NativeCoreRouting WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

/-- The real source universe lift preserves literal FullFilling on every
primitive, with the SAME labelled physical boundary catalogue. -/
theorem lift_fullFilling_iff (B:BorderedGeometry.{0,0}) (R:BoundaryRealization B)
    (alpha:B.curves.Primitive) :
    FullFilling (liftBordered.{uB,vB} B) (liftBoundary R) (ULift.up alpha) ↔FullFilling B R alpha := by
  have hDown (beta:B.curves.Primitive):
      (pointEquiv.{uB} B.surface.Point).toHomeomorph ''
        (liftBordered.{uB,vB} B).curves.trace (ULift.up beta)=B.curves.trace beta:=by
    change ULift.down '' (liftCurves B.curves).trace (ULift.up beta)=_
    rw [liftCurves_trace]
    rw [Set.image_image]
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩;exact hq
    · intro hp;exact ⟨p,hp,rfl⟩
  have hUp (beta:B.curves.Primitive):
      (pointEquiv.{uB} B.surface.Point).symm.toHomeomorph '' B.curves.trace beta=
        (liftBordered.{uB,vB} B).curves.trace (ULift.up beta):=by
    change ULift.up '' B.curves.trace beta=(liftCurves B.curves).trace (ULift.up beta)
    exact (liftCurves_trace B.curves beta).symm
  constructor
  · intro hf
    apply fullFilling_of_homeomorph_trace_across.{uB,vB,0,0} (pointEquiv.{uB} B.surface.Point).toHomeomorph
      (liftBoundary R) R (fun j=>j) (fun j=>hDown (R.curve j)) (ULift.up alpha) alpha (hDown alpha) hf
  · intro hf
    apply fullFilling_of_homeomorph_trace_across.{0,0,uB,vB} (pointEquiv.{uB} B.surface.Point).symm.toHomeomorph
      R (liftBoundary R) (fun j=>j) (fun j=>hUp (R.curve j)) alpha (ULift.up alpha) (hUp alpha) hf

/-- Every original lifted primitive has the literal lifted trace. -/
theorem lift_trace_value (B:BorderedGeometry.{0,0})
    (beta:(liftBordered.{uB,vB} B).curves.Primitive) :
    (liftBordered.{uB,vB} B).curves.trace beta=ULift.up '' B.curves.trace beta.down := by
  cases beta with
  | up beta => exact liftCurves_trace.{uB,vB} B.curves beta

/-- Source interior containment is the actual native containment, not a
formal genus/boundary assertion. -/
theorem lift_trace_interior_iff (B:BorderedGeometry.{0,0}) (beta:(liftBordered.{uB,vB} B).curves.Primitive) :
    (liftBordered.{uB,vB} B).curves.trace beta⊆intrinsicInterior (liftBordered.{uB,vB} B) ↔
      B.curves.trace beta.down⊆intrinsicInterior B := by
  cases beta with
  | up beta =>
    change (liftCurves.{uB,vB} B.curves).trace (ULift.up beta)⊆_ ↔_
    rw [liftCurves_trace.{uB,vB}]
    constructor
    · intro h p hp
      exact (mem_liftInterior B p).mp (h ⟨p,hp,rfl⟩)
    · intro h
      rintro _ ⟨p,hp,rfl⟩
      exact (mem_liftInterior B p).mpr (h hp)

/-- The final original-source intrinsic piece, on its actual original
point/primitive universes. Source FG and every whole-complement alternative
are discharged by the preceding OWN arbitrary-cut theorem. -/
theorem sourcePiece_fullFilling_intersects_interior
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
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
    ∀alpha beta:S.model.curves.Primitive,
      FullFilling S.model S.boundary alpha →
      S.model.curves.trace beta⊆intrinsicInterior S.model →
      ¬Disjoint (S.model.curves.trace beta) (S.model.curves.trace alpha) := by
  let :=source_lift_discrete B.surface l
  let :=source_lift_free B.surface l
  dsimp only
  intro alpha beta hFill hBeta hDisj
  let Q:=OriginalBD.borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd
  have hF:FullFilling Q
      (IntrinsicBoundary.boundaryRealization l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)
      alpha.down:=
    (lift_fullFilling_iff Q _ alpha.down).mp hFill
  have hI:Q.curves.trace beta.down⊆intrinsicInterior Q:=(lift_trace_interior_iff Q beta).mp hBeta
  change Disjoint ((liftBordered.{uB,vB} Q).curves.trace beta)
    ((liftBordered.{uB,vB} Q).curves.trace alpha) at hDisj
  rw [lift_trace_value.{uB,vB} Q beta,lift_trace_value.{uB,vB} Q alpha] at hDisj
  have hD:Disjoint (Q.curves.trace beta.down) (Q.curves.trace alpha.down):=by
    apply Set.disjoint_left.mpr
    intro p hpB hpA
    exact Set.disjoint_left.mp hDisj ⟨p,hpB,rfl⟩ ⟨p,hpA,rfl⟩
  exact WP.V5.FiniteCutCusp.actual_cut_fullFilling_intersects_interior W0 B hc h l F hs hd z hz
    alpha.down beta.down hF hI hD

end WP.V5.CutFillingLift
