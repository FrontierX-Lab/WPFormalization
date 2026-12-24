import Papers.WP.Proof.Local.FiniteCutCoreDictionary.NativeCut
import Papers.WP.Proof.Local.NativeCoreEmbedding.Trace
import Papers.WP.Proof.Topology.ActualFiniteCutOriginalIntrinsicPiece

/-! The SAME actual finite-cut core, without preassigning an ambient word
carrier. Its normal native map is defined on the whole completed core;
interior injectivity does not collapse paired physical boundary germs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.CutFullSupport
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.Local.NativeCoreEmbedding
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance fullLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance fullLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F:Finset (Classes.Primitive l.group))
  (hs:∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z:ℍ) (hz:z∈FiniteCut.cutOpen l.group F)
local notation "HF"=>source_lift_finite_area B.surface hc l
local notation "S"=>FiniteCut.finiteCutQuotientSurface l.group HF F hs hd z hz

def toAmbient : (S).Point→B.surface.Point :=
  fun p=>slToSource B.surface hc l (FiniteCut.closedPieceAmbientMap l.group F z p)

def actualImage : Set B.surface.Point := B.surface.project '' FiniteCut.cutComponent l.group F z

theorem toAmbient_project (x:ℍ) (hx:x∈(S).domain) :
    toAmbient B hc l F hs hd z hz ((S).project x)=B.surface.project x :=by
  unfold toAmbient
  rw [FiniteCut.finiteCutQuotientSurface_ambient_project l.group HF F hs hd z hz x hx,
    slToSource_projection]

theorem toAmbient_image_interior :
    toAmbient B hc l F hs hd z hz '' ((S).project '' interior (S).domain)=actualImage B l F z :=by
  rw [Set.image_image]
  calc
    _=B.surface.project '' interior (S).domain:=by
      apply Set.image_congr
      intro x hx
      exact toAmbient_project B hc l F hs hd z hz x (interior_subset hx)
    _=actualImage B l F z:=by
      change B.surface.project '' interior (FiniteCut.pieceDomain l.group F z)=_
      rw [FiniteCut.pieceDomain_interior_eq_component l.group F z hz]
      rfl

theorem toAmbient_preimage_interior :
    (toAmbient B hc l F hs hd z hz) ⁻¹' actualImage B l F z=
      (S).project '' interior (S).domain :=by
  ext p
  constructor
  · intro hp
    obtain ⟨x,hxD,hxp⟩:=(S).surjective_on_domain p
    have hxY:B.surface.project x∈actualImage B l F z:=by
      rw [←toAmbient_project B hc l F hs hd z hz x hxD,hxp]
      exact hp
    obtain ⟨y,hy,hyx⟩:=hxY
    have hproj:OrbitSurface.projection l.group y=OrbitSurface.projection l.group x:=
      (slToSource_bijective B.surface hc l).1 (by
        simpa only [slToSource_projection] using hyx)
    have hxOpen:x∈FiniteCut.cutOpen l.group F:=by
      have hyOpen:=FiniteCut.cutComponent_subset l.group F z hy
      change OrbitSurface.projection l.group y∉FiniteCut.cutTrace l.group F at hyOpen
      change OrbitSurface.projection l.group x∉FiniteCut.cutTrace l.group F
      rwa [←hproj]
    have hxComp: x∈FiniteCut.cutComponent l.group F z:=
      (FiniteCut.pieceDomain_inter_cutOpen l.group F z hz).subset ⟨hxD,hxOpen⟩
    refine ⟨x,?_,hxp⟩
    change x∈interior (FiniteCut.pieceDomain l.group F z)
    rwa [FiniteCut.pieceDomain_interior_eq_component l.group F z hz]
  · intro hp
    have hm:=Set.mem_image_of_mem (toAmbient B hc l F hs hd z hz) hp
    rwa [toAmbient_image_interior] at hm

theorem toAmbient_interior_injective :
    InjOn (toAmbient B hc l F hs hd z hz) ((S).project '' interior (S).domain) :=by
  intro p hp q hq he
  apply FiniteCut.IntrinsicBoundary.ambient_interior_injective l.group F z hz HF hs hd hp hq
  exact (slToSource_bijective B.surface hc l).1 he

include h in
theorem native_is_core : (S).domain=CoreCover.coreDomain (sourceDeck (S)) :=by
  rw [WP.V5.ActualCutFibre.actual_sourceDeck (sourceGroup B.surface h) l F z HF hs hd hz]
  exact WP.V5.CutCoreDictionary.native_core_eq B hc h l F hs hd z hz
end WP.V5.CutFullSupport
