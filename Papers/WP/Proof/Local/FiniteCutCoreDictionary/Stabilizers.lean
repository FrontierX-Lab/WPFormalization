import Papers.WP.Proof.Local.FiniteCutCoreDictionary.Components

/-! Actual component stabilizers agree through the SAME coherent lift.
The whole target group is computed, not supplied as a compatibility field. -/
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
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient WP.V5.ActualCutFibre
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface)) (F:Finset B.curves.Primitive)
local instance stabilizerLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance stabilizerLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (z:ℍ) (hz:z∈FiniteCut.cutOpen l.group (cutClasses B.surface hc B.curves l F))

theorem source_stabilizer_iff (a:l.group) :
    a∈FiniteCut.pieceStabilizer l.group (cutClasses B.surface hc B.curves l F) z ↔
      l.equivalence a∈componentStabilizer (sourceGroup B.surface h) (sourceCutAxes B.surface B.curves h F)
        (sourceVertex B hc h l F z hz) := by
  rw [mem_componentStabilizer_iff_region]
  change (fun p:ℍ=>(a:SL(2,ℝ)) • p) ''
      FiniteCut.cutComponent l.group (cutClasses B.surface hc B.curves l F) z = _ ↔ _
  rw [source_component_eq B hc h l F z hz]
  simp_rw [WP.V5.Stage1.CoherentLift.lift_action (sourceDeck B.surface) l a]

/-- No new PSL group is chosen: the existing actual cutSurface stabilizer
is exactly the deterministic PSL component stabilizer. -/
theorem source_stabilizer_eq :
    cutStabilizer (sourceGroup B.surface h) l (cutClasses B.surface hc B.curves l F) z=
      componentStabilizer (sourceGroup B.surface h) (sourceCutAxes B.surface B.curves h F)
        (sourceVertex B hc h l F z hz) := by
  ext g
  constructor
  · intro hg
    obtain ⟨a,ha,rfl⟩:=Subgroup.mem_map.mp hg
    exact (source_stabilizer_iff B hc h l F z hz a).mp ha
  · intro hg
    refine Subgroup.mem_map.mpr ⟨l.equivalence.symm g,?_,l.equivalence.apply_symm_apply g⟩
    apply (source_stabilizer_iff B hc h l F z hz _).mpr
    simpa only [MulEquiv.apply_symm_apply] using hg

theorem source_cutSurface_eq :
    cutSurface (sourceGroup B.surface h) l (cutClasses B.surface hc B.curves l F) z=
      componentSurface (sourceGroup B.surface h) (sourceCutAxes B.surface B.curves h F)
        (sourceVertex B hc h l F z hz) := by
  unfold cutSurface componentSurface
  rw [source_stabilizer_eq B hc h l F z hz]
end WP.V5.CutCoreDictionary
