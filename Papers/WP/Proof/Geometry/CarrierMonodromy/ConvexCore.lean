import Papers.WP.Proof.Geometry.CarrierMonodromy.SubgroupCover
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.StrongClassical
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Geometry
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity

/-! The effective convex core of an original carrier in the same
coherent lift, including containment in its true refined root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

universe u
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CarrierMonodromy

open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.V5.Local WP.V5.Local.Joint

variable (S : QuotientSurface.{u}) (hc : S.domain = univ) (l : SL2Lift (sourceDeck S))
  (K : Set S.Point) (z : ℍ) (hz : S.project z ∈ K)

local instance carrierCoreDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
local instance carrierCoreFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l
local notation "L" => carrierSubgroup S hc l K z hz
local notation "H" => carrierSubgroup_le S hc l K z hz
local instance carrierCoreSubgroupDiscrete : DiscreteTopology L := SubgroupLoops.discrete_of_le L l.group H
local instance carrierCoreSubgroupFree : IsCancelSMul L ℍ := SubgroupLoops.free_of_le L l.group H

private def carrierPSLHom : L →* PSL2 :=
  (sourceDeck S).subtype.comp (l.equivalence.toMonoidHom.comp (Subgroup.inclusion H))

/-- The true effective image of the corresponding inherited matrices. -/
def carrierPSL : Subgroup PSL2 := (carrierPSLHom S hc l K z hz).range

local notation "G" => carrierPSL S hc l K z hz

/-- The source's effective group restricted to the actual original
monodromy matrices. The matrix group stays definitionally unchanged. -/
def carrierCoherentLift : SL2Lift G where
  group := L
  equivalence := MonoidHom.ofInjective (f := carrierPSLHom S hc l K z hz)
    (Subtype.val_injective.comp (l.equivalence.injective.comp (Subgroup.inclusion_injective H)))
  projects a := l.projects (Subgroup.inclusion H a)

theorem carrierPSL_le_sourceDeck : G ≤ sourceDeck S := by
  rintro _ ⟨a,rfl⟩
  exact (l.equivalence (Subgroup.inclusion H a)).property

local instance carrierPSLDiscrete : DiscreteTopology G :=
  DiscreteTopology.of_subset (CollarLifted.actual_sourceDeck_discrete S)
    (carrierPSL_le_sourceDeck S hc l K z hz)

local instance carrierPSLFree : IsCancelSMul G ℍ := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro a x ha
  have he := sourceDeck_free S ⟨(a : PSL2),carrierPSL_le_sourceDeck S hc l K z hz a.property⟩ x ha
  exact Subtype.ext (congrArg (fun s : sourceDeck S => (s : PSL2)) he)

theorem carrierPSL_finite_core_geometry (hFG : Subgroup.FG L) (hNon : ¬IsCyclic L) :
    (interior (CoreCover.coreDomain G)).Nonempty ∧
      LocallyGeodesicBoundary (CoreCover.coreDomain G) ∧
      OrbitSurface.area L (imageDomain L (CoreCover.coreDomain G)) ≠ ⊤ ∧
      IsCompact (OrbitSurface.projection L '' frontier (CoreCover.coreDomain G)) := by
  let f := carrierCoherentLift S hc l K z hz
  let : Group.FG f.group := (Group.fg_iff_subgroup_fg f.group).mpr hFG
  have hG : Group.FG G := Group.fg_of_surjective (f := f.equivalence.toMonoidHom) f.equivalence.surjective
  have hcG : ¬IsCyclic G := by
    intro h
    let : IsCyclic G := h
    exact hNon (isCyclic_of_injective f.equivalence.toMonoidHom f.equivalence.injective)
  exact StrongFGCore.Classical.finitelyGenerated_core_geometry G f
    ((Group.fg_iff_subgroup_fg G).mp hG) hcG

/-- A finite carrier whose true monodromy stabilizes the refined root
has its entire effective convex core in that very lifted root. -/
theorem carrierPSL_core_subset_actual_refined_root
    (F : Finset (Classes.Primitive l.group)) (hzCut : z ∈ cutOpen l.group F)
    (hSub : L ≤ pieceGroup l.group F z) :
    CoreCover.coreDomain G ⊆ pieceDomain l.group F z := by
  let f := carrierCoherentLift S hc l K z hz
  apply CoreCover.coreDomain_subset_invariant_convex G _ (pieceDomain_closed l.group F z)
    (pieceDomain_geodesicallyConvex l.group F z)
    ⟨z,subset_closure (mem_cutComponent l.group F z hzCut)⟩
  intro a y hy
  let b := f.equivalence.symm a
  have hb : (f.equivalence b : PSL2) • y = (b : SL(2,ℝ)) • y :=
    CoherentLift.lift_action G f b y
  rw [f.equivalence.apply_symm_apply] at hb
  rw [hb]
  exact pieceDomain_invariant l.group F z ⟨b,hSub b.property⟩ y hy

end WP.V5.Stage1.CarrierMonodromy
