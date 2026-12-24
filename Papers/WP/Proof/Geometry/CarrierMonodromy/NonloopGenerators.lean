import Papers.WP.Proof.Geometry.CarrierMonodromy.Neighborhood
import Papers.WP.Proof.Topology.FiniteGraph.CWOmitTreeEdge

/-! The actual spine monodromy needs at most two generators when one of
the three physical edges connects distinct vertices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

universe u
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CarrierMonodromy

open WP.External.HyperbolicPacking WP.External.ShortRegularNeighborhoodGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint

variable (S : QuotientSurface.{u}) (hc : S.domain = univ)
  (l : SL2Lift (sourceDeck S)) (N : EmbeddedNetwork.{u,0} S.Point)
  [PreconnectedSpace N.support]

local instance carrierTreeDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
local instance carrierTreeFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l

/-- The edge omitted from generators is an actual physical edge with
different endpoints, under the same network's characteristic map. -/
theorem carrierDeckGroup_generators_omit_nonloop
    (z : ℍ) (hz : S.project z ∈ N.support)
    (e : N.Edge) (hne : N.curve e (N.start e) ≠ N.curve e (N.finish e)) :
    ∃ t : Finset l.group,
      Subgroup.closure (t : Set l.group) = carrierDeckGroup S hc l N.support z hz ∧
      t.card + 1 ≤ Nat.card N.Edge := by
  classical
  let : CWComplex (univ : Set N.support) := networkCW N
  let : CWComplex.Finite (univ : Set N.support) := networkCW_finite N
  let v := (networkCW_one_cells_equiv N).symm e
  have hv : WP.Topology.FiniteGraphPI1.leftVertex v ≠ WP.Topology.FiniteGraphPI1.rightVertex v := by
    intro h
    apply hne
    have he : RelCWComplex.map 1 v (-1) = RelCWComplex.map 1 v 1 := by
      rw [← WP.Topology.FiniteGraphPI1.vertexPoint_left v,← WP.Topology.FiniteGraphPI1.vertexPoint_right v,h]
    have h₀ : (-1 : Fin 1 → ℝ) ∈ Metric.closedBall 0 1 := (finOne_mem_closedBall _).mpr (by norm_num)
    have h₁ : (1 : Fin 1 → ℝ) ∈ Metric.closedBall 0 1 := (finOne_mem_closedBall _).mpr (by norm_num)
    change edgeSupportCell N e (-1) = edgeSupportCell N e 1 at he
    have h' := congrArg (fun x : N.support => x.val) he
    rw [edgeSupportCell_coe N e h₀,edgeSupportCell_coe N e h₁] at h'
    simpa [edgeCharacteristic,edgeCoordinate] using h'
  let x : N.support := ⟨S.project z,hz⟩
  obtain ⟨s,hs,hCard⟩ := WP.Topology.FiniteGraphPI1.generators_omit_nonloop_edge
    (x := x) (fun n hn => networkCW_high_cells_empty N n hn) v hv
  rw [networkCW_one_cells_card N] at hCard
  let f := carrierMonodromy S hc l N.support z hz
  let r := s.image f
  have hr : Subgroup.closure (r : Set l.groupᵐᵒᵖ) = f.range := by
    rw [Finset.coe_image,← MonoidHom.map_closure,hs,← MonoidHom.range_eq_map]
  let t := r.image MulOpposite.unop
  have hset : MulOpposite.op ⁻¹' (r : Set l.groupᵐᵒᵖ) = (t : Set l.group) := by
    ext a
    change MulOpposite.op a ∈ r ↔ a ∈ r.image MulOpposite.unop
    constructor
    · intro ha
      exact Finset.mem_image.mpr ⟨MulOpposite.op a,ha,rfl⟩
    · intro ha
      obtain ⟨b,hb,he⟩ := Finset.mem_image.mp ha
      have hEq : b = MulOpposite.op a := MulOpposite.unop_injective he
      exact hEq ▸ hb
  have hClear := congrArg Subgroup.unop hr
  rw [Subgroup.unop_closure,hset] at hClear
  exact ⟨t,hClear,(Nat.add_le_add_right (Finset.card_image_le.trans Finset.card_image_le) 1).trans hCard⟩

/-- The original compact neighborhood inherits the improved bound in its
literal SL monodromy subgroup, by its actual relative deformation. -/
theorem carrierSubgroup_generators_omit_nonloop
    (D : NeighborhoodData N) (z : ℍ)
    (hzN : S.project z ∈ N.support) (hzD : S.project z ∈ D.region)
    (e : N.Edge) (hne : N.curve e (N.start e) ≠ N.curve e (N.finish e)) :
    ∃ t : Finset SL(2,ℝ),
      Subgroup.closure (t : Set SL(2,ℝ)) = carrierSubgroup S hc l D.region z hzD ∧
      t.card + 1 ≤ Nat.card N.Edge := by
  classical
  obtain ⟨s,hs,hCard⟩ := carrierDeckGroup_generators_omit_nonloop S hc l N z hzN e hne
  refine ⟨s.image l.group.subtype,?_,(Nat.add_le_add_right Finset.card_image_le 1).trans hCard⟩
  unfold carrierSubgroup
  rw [carrierDeckGroup_eq_spine_of_fixed_homeomorph S hc l N D D.region
    (Homeomorph.refl D.region) (fun _ _ => rfl) z hzN hzD,
    Finset.coe_image,← MonoidHom.map_closure,hs]

end WP.V5.Stage1.CarrierMonodromy
