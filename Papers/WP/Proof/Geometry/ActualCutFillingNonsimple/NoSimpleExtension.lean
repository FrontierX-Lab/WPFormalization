import Papers.WP.Proof.Geometry.ActualCutFillingNonsimple.ChildStabilizer
import Papers.WP.Proof.Geometry.ActualFiniteCutCusp.FiniteGeneration
import Papers.WP.Proof.Topology.ActualFiniteCutOriginalIntrinsicPiece
import Papers.WP.Proof.External.BorderedGeodesicClassics

/-! A literal FullFilling primitive cannot have its whole ambient trace
contained in any genuine finite simple disjoint extension cut. Both the
child group and the parent face are actual quotient constructions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v w uB vB
open Set _root_.Topology
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.CutFillingNonsimple
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.FiniteCutCusp
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

/-- The actual chamber projected to the old core is connected and avoids
the primitive when its entire actual ambient trace is in the new cut.
Therefore its actual group is cyclic by literal FullFilling alternatives. -/
theorem extended_child_group_cyclic
    (Delta:Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (hf:OrbitSurface.area Delta univ≠⊤)
    (F E:Finset (Classes.Primitive Delta)) (hFE:F⊆E)
    (hs:∀a∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta a).axis)
      (Ico 0 (Classes.length Delta a)))
    (hd:∀a∈F,∀b∈F,a≠b→Disjoint (Classes.trace Delta a) (Classes.trace Delta b))
    (z:ℍ) (hz:z∈cutOpen Delta F) (w:ℍ)
    (hw:w∈cutComponent Delta F z) (hwE:w∈cutOpen Delta E)
    (alpha:((OriginalBD.borderedGeometry Delta F z hz hf hs hd)).curves.Primitive)
    (R:BoundaryRealization (OriginalBD.borderedGeometry Delta F z hz hf hs hd))
    (hFill:FullFilling (OriginalBD.borderedGeometry Delta F z hz hf hs hd) R alpha)
    (hTrace:closedPieceAmbientMap Delta F z ''
      ((OriginalBD.borderedGeometry Delta F z hz hf hs hd)).curves.trace alpha⊆cutTrace Delta E) :
    IsCyclic (pieceGroup Delta E w) :=by
  let K:=pieceGroup Delta F z
  let Q:=OriginalBD.borderedGeometry Delta F z hz hf hs hd
  have hsub:=actual_component_mono_at Delta hFE z w hw
  let q:C(cutComponent Delta E w,Q.surface.Point):=⟨
    fun x=>⟨OrbitSurface.projection K x.val,
      ⟨x.val,(hsub x.property |> component_subset_interior_domain Delta F z |> interior_subset),rfl⟩⟩,
    ((OrbitSurface.continuous_projection K).comp continuous_subtype_val).subtype_mk _⟩
  have hq (x:cutComponent Delta E w):closedPieceAmbientMap Delta F z (q x)=
      OrbitSurface.projection Delta x.val:=ambientMap_project Delta F z x.val
  have hAvoid (x:cutComponent Delta E w):q x∉Q.curves.trace alpha:=by
    intro hx
    have he:=hTrace ⟨q x,hx,rfl⟩
    rw [hq x] at he
    exact cutComponent_subset Delta E w x.property he
  have hwc:=mem_cutComponent Delta E w hwE
  let p:=q ⟨w,hwc⟩
  let :PreconnectedSpace (cutComponent Delta E w):=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hpre:IsPreconnected (range q):=isPreconnected_range q.continuous
  have hreg:range q⊆curveComplementComponent Q alpha p:=
    hpre.subset_connectedComponentIn (mem_range_self (f:=q) ⟨w,hwc⟩) (by
      rintro _ ⟨x,rfl⟩;exact hAvoid x)
  let U:=fullOrbit Delta hf F hs hd z hz '' curveComplementComponent Q alpha p
  have hUW:OrbitSurface.projection K w∈U:=
    ⟨p,hreg (mem_range_self (f:=q) ⟨w,hwc⟩),rfl⟩
  let :IsCyclic (MulAction.stabilizer K
      (connectedComponentIn (OrbitSurface.projection K ⁻¹' U) w)):=
    fullFilling_face_stabilizer_cyclic Delta hf F hs hd z hz alpha R hFill p
      (hAvoid ⟨w,hwc⟩) w hUW
  apply child_group_cyclic_of_region Delta F E hFE z w hw hwE U
  intro x hx
  exact ⟨q ⟨x,hx⟩,hreg (mem_range_self (f:=q) ⟨x,hx⟩),rfl⟩

/-- No whole FullFilling trace is supported in a genuine finite simple
extension cut: one actual child has noncyclic group, whereas the SAME
child would lie in a cyclic disk/cylinder FullFilling face. No desired
nonsimplicity/minimum/recording or group classification field is assumed. -/
theorem no_fullFilling_trace_in_simple_extension
    {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} Psi}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (l:SL2Lift (sourceDeck B.surface))
    (F E:Finset (Classes.Primitive l.group)) (hFE:F⊆E)
    (hs:let :=source_lift_free B.surface l
      ∀a∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
        (Ico 0 (Classes.length l.group a)))
    (hd:let :=source_lift_free B.surface l
      ∀a∈F,∀b∈F,a≠b→Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
    (hsE:let :=source_lift_free B.surface l
      ∀a∈E,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
        (Ico 0 (Classes.length l.group a)))
    (hdE:let :=source_lift_free B.surface l
      ∀a∈E,∀b∈E,a≠b→Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
    (z:ℍ) (hz:z∈cutOpen l.group F) :
    let :=source_lift_discrete B.surface l
    let :=source_lift_free B.surface l
    let hf:=source_lift_finite_area B.surface hc l
    let Q:=OriginalBD.borderedGeometry l.group F z hz hf hs hd
    ∀alpha:Q.curves.Primitive,∀R:BoundaryRealization Q,
      FullFilling Q R alpha→¬closedPieceAmbientMap l.group F z '' Q.curves.trace alpha⊆cutTrace l.group E :=by
  let :=source_lift_discrete B.surface l
  let :=source_lift_free B.surface l
  dsimp only
  intro alpha R hFill hTrace
  obtain ⟨w,hw,hwE⟩:=exists_chamber_point_off_cut l.group F E z hz
  let :IsCyclic (pieceGroup l.group E w):=extended_child_group_cyclic l.group
    (source_lift_finite_area B.surface hc l) F E hFE hs hd z hz w hw hwE alpha R hFill hTrace
  exact actual_cut_SL_group_noncyclic W0 B hc h l E hsE hdE w hwE inferInstance

/-- FullFilling on an ANY actual finite-cut core is genuinely interior
and its SAME ambient projected primitive is nonsimple. This is OWN:
ordinary geodesic-boundary dichotomy supplies no filling/NS conclusion. -/
theorem fullFilling_ambient_nonsimple_and_interior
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
    let hf:=source_lift_finite_area B.surface hc l
    let Q:=OriginalBD.borderedGeometry l.group F z hz hf hs hd
    let R:=IntrinsicBoundary.boundaryRealization l.group F z hz hf hs hd
    ∀alpha:Q.curves.Primitive,FullFilling Q R alpha→
      Q.curves.trace alpha⊆intrinsicInterior Q ∧
      ¬SimpleTrace (CompleteFiniteType.completeBorderedGeometry l.group hf)
        (IntrinsicBoundary.ambientPrimitiveImage l.group F z hz hs hd alpha) :=by
  let :=source_lift_discrete B.surface l
  let :=source_lift_free B.surface l
  dsimp only
  intro alpha hFill
  let hf:=source_lift_finite_area B.surface hc l
  let Q:=OriginalBD.borderedGeometry l.group F z hz hf hs hd
  let R:=IntrinsicBoundary.boundaryRealization l.group F z hz hf hs hd
  let delta:=IntrinsicBoundary.ambientPrimitiveImage l.group F z hz hs hd alpha
  have hTrace:closedPieceAmbientMap l.group F z '' Q.curves.trace alpha=
      Classes.trace l.group delta:=
    IntrinsicBoundary.ambientPrimitiveImage_trace l.group F z hz hs hd hf alpha
  have hNon:(intrinsicInterior Q).Nonempty:=
    ⟨Q.surface.project z,z,component_subset_interior_domain l.group F z
      (mem_cutComponent l.group F z hz),rfl⟩
  obtain ⟨BC,_,_⟩:=WP.Geometry.Classical.bordered_geodesic_classics Q R hNon
  have hInterior:Q.curves.trace alpha⊆intrinsicInterior Q:=by
    rcases BC.interior_or_boundary alpha with hi|⟨j,hj⟩
    · exact hi
    · apply False.elim
      apply no_fullFilling_trace_in_simple_extension W0 B hc h l F F
        (fun _ hh=>hh) hs hd hs hd z hz alpha R hFill
      rw [hTrace]
      change Classes.trace l.group (IntrinsicBoundary.ambientPrimitiveImage l.group F z hz hs hd alpha)⊆_
      rw [←hj,IntrinsicBoundary.boundary_projection_original]
      intro p hp
      exact ⟨_,(boundaryComponentLift l.group F hs hd z hz
        (IntrinsicBoundary.physicalIndex l.group F z hz hf hs hd j)).val.1.property,hp⟩
  refine ⟨hInterior,?_⟩
  intro hSimple
  have hi:Classes.trace l.group delta⊆ambientComponentImage l.group F z:=by
    rw [←hTrace,←IntrinsicBoundary.ambient_image_interior l.group F z hz hf hs hd]
    exact image_mono hInterior
  have hAvoid:Disjoint (Classes.trace l.group delta) (cutTrace l.group F):=by
    apply Set.disjoint_left.mpr
    intro p hp hCut
    obtain ⟨x,hx,rfl⟩:=hi hp
    exact cutComponent_subset l.group F z hx hCut
  have hsE:∀a∈insert delta F,
      InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
        (Ico 0 (Classes.length l.group a)):=by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact hSimple
    · exact hs a ha
  have hdE:∀a∈insert delta F,∀b∈insert delta F,a≠b→
      Disjoint (Classes.trace l.group a) (Classes.trace l.group b):=by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl|ha
    · rcases Finset.mem_insert.mp hb with rfl|hb
      · exact (hab rfl).elim
      · exact hAvoid.mono_right (show Classes.trace l.group b⊆cutTrace l.group F from fun p hp=>⟨b,hb,hp⟩)
    · rcases Finset.mem_insert.mp hb with rfl|hb
      · exact (hAvoid.mono_right (show Classes.trace l.group a⊆cutTrace l.group F from fun p hp=>⟨a,ha,hp⟩)).symm
      · exact hd a ha b hb hab
  apply no_fullFilling_trace_in_simple_extension W0 B hc h l F (insert delta F)
    (Finset.subset_insert _ _) hs hd hsE hdE z hz alpha R hFill
  rw [hTrace]
  exact fun p hp=>⟨delta,Finset.mem_insert_self _ _,hp⟩

end WP.V5.CutFillingNonsimple
