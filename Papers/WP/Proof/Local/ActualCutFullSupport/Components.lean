import Papers.WP.Proof.Local.ActualCutFullSupport.Graph
import Papers.WP.Proof.Local.NativeWordHull.ClopenComponents

/-! Whole ambient word components, not components truncated by a chosen
core boundary. The SAME actual component is obtained by a proved clopen
partition, without individual-conjugacy/common-coset shortcuts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.CutFullSupport
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.Local.NativeWordHull
open WP.V5.Local.SupportConjugation WP.V5.Local.TupleAnnular
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance compLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance compLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F:Finset (Classes.Primitive l.group))
  (hs:∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z:ℍ) (hz:z∈FiniteCut.cutOpen l.group F)
local notation "HF"=>source_lift_finite_area B.surface hc l
local notation "S"=>FiniteCut.finiteCutQuotientSurface l.group HF F hs hd z hz

include hc

theorem liftedImage_subset_cutOpen :
    B.surface.project ⁻¹' actualImage B l F z⊆FiniteCut.cutOpen l.group F:=by
  intro x hx
  obtain ⟨y,hy,hyx⟩:=hx
  have hproj:OrbitSurface.projection l.group y=OrbitSurface.projection l.group x:=
    (slToSource_bijective B.surface hc l).1 (by simpa only [slToSource_projection] using hyx)
  have hyOpen:=FiniteCut.cutComponent_subset l.group F z hy
  change OrbitSurface.projection l.group y∉FiniteCut.cutTrace l.group F at hyOpen
  change OrbitSurface.projection l.group x∉FiniteCut.cutTrace l.group F
  rwa [←hproj]

include hz

theorem liftedImage_component :
    connectedComponentIn (B.surface.project ⁻¹' actualImage B l F z) z=
      FiniteCut.cutComponent l.group F z:=by
  apply Subset.antisymm
  · exact connectedComponentIn_mono z (liftedImage_subset_cutOpen B hc l F z)
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (FiniteCut.mem_cutComponent l.group F z hz) (fun x hx=>⟨x,hx,rfl⟩)

include hs hd in
theorem interior_eq_liftedImage_component :
    interior (S).domain=connectedComponentIn (B.surface.project ⁻¹' actualImage B l F z) z:=by
  rw [liftedImage_component B hc l F z hz]
  exact FiniteCut.pieceDomain_interior_eq_component l.group F z hz

include h hs hd

theorem whole_word_component_eq {j:ℕ} (a:Fin j→PSL2) (ha:∀i,a i∈sourceDeck (S))
    (p:ℍ) (hpI:p∈interior (S).domain) (hpG:p∈B.surface.project ⁻¹' wordGraph B.surface a) :
    connectedComponentIn (B.surface.project ⁻¹' wordGraph B.surface a) p=
      connectedComponentIn (interior (S).domain∩B.surface.project ⁻¹' wordGraph B.surface a) p:=by
  let G:=B.surface.project ⁻¹' wordGraph B.surface a
  let f:G→wordGraph B.surface a:=fun q=>⟨B.surface.project q.val,q.property⟩
  have hf:Continuous f:=((CoreCover.source_projection_continuous B.surface hc).comp
    continuous_subtype_val).subtype_mk _
  have hcl:IsClopen {q:G|q.val∈B.surface.project ⁻¹' actualImage B l F z}:=
    (image_clopen_in_wordGraph B hc h l F hs hd z hz a ha).preimage hf
  have he:=graph_component_eq_inter_component G (B.surface.project ⁻¹' actualImage B l F z)
    hcl z p hpG ((interior_eq_liftedImage_component B hc l F hs hd z hz).subset hpI)
  rwa [←interior_eq_liftedImage_component B hc l F hs hd z hz] at he

theorem native_full_iff_whole_component {j:ℕ} (a:Fin j→PSL2) (ha:∀i,a i∈sourceDeck (S)) :
    wordHullFillsDomain (S) a ↔
      ∃p∈interior (S).domain∩B.surface.project ⁻¹' wordGraph B.surface a,
        closedGeodesicHull (connectedComponentIn (B.surface.project ⁻¹' wordGraph B.surface a) p)=(S).domain:=by
  have he:=finiteCut_word_hull_iff_interior l.group HF F hs hd z hz
    (WP.V5.ActualCutFibre.actual_regularity (sourceGroup B.surface h) l F z HF hs hd hz)
    (native_is_core B hc h l F hs hd z hz) a ha
  rw [upstairs_graph_interior B hc h l F hs hd z hz a ha] at he
  rw [he]
  constructor
  · rintro ⟨p,hp,hh⟩
    exact ⟨p,hp,by rwa [whole_word_component_eq B hc h l F hs hd z hz a ha p hp.1 hp.2]⟩
  · rintro ⟨p,hp,hh⟩
    exact ⟨p,hp,by rwa [←whole_word_component_eq B hc h l F hs hd z hz a ha p hp.1 hp.2]⟩
theorem full_ambient_hull_image {j:ℕ} (a:Fin j→PSL2) (ha:∀i,a i∈sourceDeck (S))
    (hFull:wordHullFillsDomain (S) a) :
    ∃p∈interior (S).domain∩B.surface.project ⁻¹' wordGraph B.surface a,
      B.surface.project '' interior (closedGeodesicHull
        (connectedComponentIn (B.surface.project ⁻¹' wordGraph B.surface a) p))=actualImage B l F z:=by
  obtain ⟨p,hp,hh⟩:=(native_full_iff_whole_component B hc h l F hs hd z hz a ha).mp hFull
  refine ⟨p,hp,?_⟩
  rw [hh]
  change B.surface.project '' interior (FiniteCut.pieceDomain l.group F z)=_
  rw [FiniteCut.pieceDomain_interior_eq_component l.group F z hz]
  rfl

omit h hc hs hd in
theorem actualImage_nonempty : (actualImage B l F z).Nonempty:=
  ⟨B.surface.project z,z,FiniteCut.mem_cutComponent l.group F z hz,rfl⟩
end WP.V5.CutFullSupport
