import Papers.WP.Proof.Geometry.ActualCorePI1.ActualOrbit
import Papers.WP.Proof.Geometry.CarrierMonodromy.Original

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CorePI1
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Critical.ShortConfiguration

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "F" => actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- The existing original graph monodromy factors through the ACTUAL
constructed carrier map and literal cut subgroup inclusion. -/
theorem carrierMonodromy_factorization
    (a : FundamentalGroup N.support ⟨B.surface.project z, hN.symm ▸ hz⟩) :
    CarrierMonodromy.carrierMonodromy B.surface hc l N.support z (hN.symm ▸ hz) a =
      MulOpposite.op (Subgroup.inclusion (FiniteCut.pieceGroup_le l.group F z)
        (Loops.fundamentalGroupEquiv K z
          (FundamentalGroup.mapOfEq (carrierFullMap B hc l s z hz N hN hNon)
            (carrierFullMap_base B hc l s z hz N hN hNon) a)).unop) := by
  have hMaps : FundamentalGroup.mapOfEq (CarrierMonodromy.carrierMap B.surface hc l N.support)
      (CarrierMonodromy.carrierMap_basepoint B.surface hc l N.support z (hN.symm ▸ hz)) =
      (FundamentalGroup.map (SubgroupLoops.inclusion K l.group (FiniteCut.pieceGroup_le l.group F z))
        (OrbitSurface.projection K z)).comp
      (FundamentalGroup.mapOfEq (carrierFullMap B hc l s z hz N hN hNon)
        (carrierFullMap_base B hc l s z hz N hN hNon)) := by
    have h := pi1_mapOfEq_comp (carrierFullMap B hc l s z hz N hN hNon)
      (SubgroupLoops.inclusion K l.group (FiniteCut.pieceGroup_le l.group F z))
      (carrierFullMap_base B hc l s z hz N hN hNon)
    simpa only [carrierFullMap_factorization B hc l s z hz N hN hNon] using h
  change Loops.fundamentalGroupEquiv l.group z
    (FundamentalGroup.mapOfEq (CarrierMonodromy.carrierMap B.surface hc l N.support)
      (CarrierMonodromy.carrierMap_basepoint B.surface hc l N.support z (hN.symm ▸ hz)) a) = _
  rw [hMaps]
  apply MulOpposite.unop_injective
  exact subgroup_fundamentalGroupEquiv_natural K l.group (FiniteCut.pieceGroup_le l.group F z) z _

/-- Every actual cut-subgroup matrix belongs to the literal original
network monodromy IMAGE. This is the previously proved actual group
identity, not a new subgroup or surjectivity premise. -/
theorem actualCutGroup_member_monodromy (g : K) :
    Subgroup.inclusion (FiniteCut.pieceGroup_le l.group F z) g ∈
      CarrierMonodromy.carrierDeckGroup B.surface hc l N.support z (hN.symm ▸ hz) := by
  have hg : (g : SL(2, ℝ)) ∈ (CarrierNative.inheritedLift B hc l s z hz).group := by
    rw [← actualBoundaryCut_group B hc l s z hz N hN hNon]
    exact g.property
  rw [CarrierNative.inheritedLift_group_eq] at hg
  obtain ⟨a, ha, he⟩ := Subgroup.mem_map.mp hg
  have hga : Subgroup.inclusion (FiniteCut.pieceGroup_le l.group F z) g = a := Subtype.ext he.symm
  rw [CarrierComponents.carrierDeckGroup_congr B.surface hc l N.support (carrier B s)
    hN z (hN.symm ▸ hz) hz, hga]
  exact ha

/-- The ACTUAL carrier map onto the SAME complete cut-subgroup quotient
is surjective on π₁. The preimage is supplied by the defining original
monodromy image and the proved literal group identity. -/
theorem carrierFullMap_pi1_surjective :
    Function.Surjective (FundamentalGroup.mapOfEq (carrierFullMap B hc l s z hz N hN hNon)
      (carrierFullMap_base B hc l s z hz N hN hNon)) := by
  intro b
  let g := (Loops.fundamentalGroupEquiv K z b).unop
  have hm := actualCutGroup_member_monodromy B hc l s z hz N hN hNon g
  obtain ⟨a, ha⟩ := (CarrierMonodromy.mem_carrierDeckGroup B.surface hc l N.support z
    (hN.symm ▸ hz) (Subgroup.inclusion (FiniteCut.pieceGroup_le l.group F z) g)).mp hm
  refine ⟨a, ?_⟩
  apply (Loops.fundamentalGroupEquiv K z).injective
  apply MulOpposite.unop_injective
  apply Subgroup.inclusion_injective (FiniteCut.pieceGroup_le l.group F z)
  have h := carrierMonodromy_factorization B hc l s z hz N hN hNon a
  rw [ha] at h
  exact (congrArg MulOpposite.unop h).symm

end WP.V5.Stage1.CorePI1
