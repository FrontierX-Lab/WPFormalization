import Papers.WP.Proof.Local.FiniteCutCoreDictionary.Core
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.FiniteCut

/-! Every given native finite cut comes from the COMPLETE original primitive
catalogue through its proved bijection. This is not a selected subcatalogue. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.CutCoreDictionary
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.CoreCover
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.PrimitiveTransport WP.V5.ActualCutFibre
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance nativeLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance nativeLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F:Finset (Classes.Primitive l.group))

/-- The original source family of the GIVEN complete native finite cut. -/
def originalCut : Finset B.curves.Primitive :=
  F.map (primitiveEquiv B.surface hc B.curves l).symm.toEmbedding

/-- The native cut is unchanged, including its individual actual classes. -/
theorem cutClasses_originalCut :
    cutClasses B.surface hc B.curves l (originalCut B hc l F)=F := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨b,hb,rfl⟩:=Finset.mem_map.mp ha
    obtain ⟨c,hcF,rfl⟩:=Finset.mem_map.mp hb
    simpa only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using hcF
  · intro ha
    exact Finset.mem_map.mpr ⟨_,Finset.mem_map.mpr ⟨a,ha,rfl⟩,
      (primitiveEquiv B.surface hc B.curves l).apply_symm_apply a⟩

variable (hs:∀a∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
    (Ico 0 (Classes.length l.group a)))
  (hd:∀a∈F,∀b∈F,a≠b→Disjoint (Classes.trace l.group a) (Classes.trace l.group b))

include hs in
theorem originalCut_simple : ∀a∈originalCut B hc l F,SimpleTrace B a := by
  intro a ha
  obtain ⟨b,hb,rfl⟩:=Finset.mem_map.mp ha
  apply (primitiveEquiv_simpleTrace_iff B hc l _).mpr
  simpa only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using hs b hb

include hd in
theorem originalCut_disjoint : ∀a∈originalCut B hc l F,∀b∈originalCut B hc l F,a≠b→
    Disjoint (B.curves.trace a) (B.curves.trace b) := by
  intro a ha b hb hab
  obtain ⟨c,hcF,rfl⟩:=Finset.mem_map.mp ha
  obtain ⟨d,hdF,rfl⟩:=Finset.mem_map.mp hb
  apply (primitiveEquiv_disjoint_iff B.surface hc B.curves l _ _).mp
  simp only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply]
  apply hd c hcF d hdF
  intro he
  exact hab (congrArg (primitiveEquiv B.surface hc B.curves l).symm he)

include hc hs hd

/-- No hCore input remains. It holds for EVERY given finite simple/disjoint
native cut and its SAME chosen point/component, including the empty cut. -/
theorem native_core_eq (z:ℍ) (hz:z∈FiniteCut.cutOpen l.group F) :
    FiniteCut.pieceDomain l.group F z=
      coreDomain (cutSurface (sourceGroup B.surface h) l F z).val.group := by
  have he:=cutClasses_originalCut B hc l F
  have hz':z∈FiniteCut.cutOpen l.group
      (cutClasses B.surface hc B.curves l (originalCut B hc l F)):=by rw [he];exact hz
  have out:=source_core_eq B hc h l (originalCut B hc l F)
    (originalCut_simple B hc l F hs) (originalCut_disjoint B hc l F hd) z hz'
  simpa only [he] using out
end WP.V5.CutCoreDictionary
