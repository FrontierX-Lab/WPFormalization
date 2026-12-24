import Papers.WP.Proof.Local.PreassignedCut.TraceCatalogue
import Papers.WP.Proof.Local.CoreSL.TraceCut
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.FiniteCut

/-! Recover an original primitive class from full trace containment in the
SAME actual finite simple/disjoint source catalogue, using the given lift. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.CarrierRootedCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.PrimitiveTransport
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (l:SL2Lift (sourceDeck B.surface))
local instance traceLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance traceLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l

include hc l in
theorem source_primitive_mem_cut (F:Finset B.curves.Primitive)
    (hs:∀c∈F,SimpleTrace B c)
    (hd:∀c∈F,∀d∈F,c≠d→Disjoint (B.curves.trace c) (B.curves.trace d))
    (gamma:B.curves.Primitive) (hgamma:B.curves.trace gamma⊆⋃c∈F,B.curves.trace c) : gamma∈F := by
  let e:=primitiveEquiv B.surface hc B.curves l
  have hsub:Classes.trace l.group (e gamma)⊆cutTrace l.group (cutClasses B.surface hc B.curves l F):=by
    intro p hp
    have hpS:sourceIsometry B.surface hc l p∈B.curves.trace gamma:=
      primitiveEquiv_trace B.surface hc B.curves l gamma ▸ ⟨p,hp,rfl⟩
    obtain ⟨c,hcF,hpc⟩:=mem_iUnion₂.mp (hgamma hpS)
    refine ⟨e c,Finset.mem_map.mpr ⟨c,hcF,rfl⟩,?_⟩
    rw [←primitiveEquiv_trace B.surface hc B.curves l c] at hpc
    obtain ⟨q,hq,hqp⟩:=hpc
    exact (sourceIsometry B.surface hc l).injective hqp ▸ hq
  have hm:=primitive_mem_cut_of_trace_subset l.group (cutClasses B.surface hc B.curves l F)
    (mappedFiniteCut_simple B.surface hc B.curves l F hs)
    (mappedFiniteCut_disjoint B.surface hc B.curves l F hd) (e gamma) hsub
  obtain ⟨c,hcF,he⟩:=Finset.mem_map.mp hm
  exact e.injective he ▸ hcF
end WP.V5.CarrierRootedCut
