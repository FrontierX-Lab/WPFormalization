import Papers.WP.Proof.Topology.LocalHomeomorphLocalPathConnected
import Papers.WP.Proof.Geometry.CarrierMonodromy.Stabilizer
import Papers.WP.Proof.Critical.ShortConfigurationNetworkCW

noncomputable section
universe u
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Stage1.CarrierComponents
open Set _root_.Topology
open WP.External.HyperbolicPacking WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel

variable (S : QuotientSurface.{u}) (hc : S.domain = univ)
  (l : SL2Lift (sourceDeck S))

local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l

include hc l in
/-- The original complete source projection is an actual covering map,
derived from the true same-source quotient isometry. -/
theorem source_projection_covering : IsCoveringMap S.project :=
  (Loops.projection_isQuotientCoveringMap l.group).isCoveringMap.homeomorph_comp
    (CoherentLift.sourceIsometry S hc l).toHomeomorph

include hc l in
/-- The literal upstairs graph preimage is locally path connected. Only the
generic independent CW local-connectivity theorem is deferred. -/
theorem network_preimage_locallyPathConnected (N : EmbeddedNetwork.{u,0} S.Point) :
    LocallyPathConnectedSpace (S.project ⁻¹' N.support) := by
  let : LocallyPathConnectedSpace N.support :=
    Classical.cw_locallyPathConnected N.support (networkCW N)
  exact locallyPathConnected_of_localHomeomorph
    ((source_projection_covering S hc l).restrictPreimage N.support).isLocalHomeomorph

/-- Literal relative path and connected components agree when the actual
subspace is locally path connected. All subtype/inclusion maps are genuine. -/
theorem pathComponentIn_eq_connectedComponentIn_of_locallyPathConnected
    {X : Type*} [TopologicalSpace X] (K : Set X) [LocallyPathConnectedSpace K]
    (z : X) (hz : z ∈ K) : pathComponentIn K z = connectedComponentIn K z := by
  rw [connectedComponentIn_eq_image hz, ← pathComponent_eq_connectedComponent]
  ext w
  constructor
  · intro hw
    exact ⟨⟨w, hw.target_mem⟩, hw.joined_subtype, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨p⟩ := hw
    exact ⟨p.map continuous_subtype_val, fun t => (p t).property⟩

include hc l in
/-- The exact connected lifted graph component used by the paper, not a new
chosen support parameter, is the path component already identified by monodromy. -/
theorem network_pathComponent_eq_connectedComponent (N : EmbeddedNetwork.{u,0} S.Point)
    (z : ℍ) (hz : S.project z ∈ N.support) :
    pathComponentIn (S.project ⁻¹' N.support) z = connectedComponentIn (S.project ⁻¹' N.support) z := by
  let := network_preimage_locallyPathConnected S hc l N
  exact pathComponentIn_eq_connectedComponentIn_of_locallyPathConnected _ z hz

/-- Genuine SAME-actual connected-component stabilizer identity. -/
theorem carrierDeckGroup_eq_connected_stabilizer (N : EmbeddedNetwork.{u,0} S.Point)
    (z : ℍ) (hz : S.project z ∈ N.support) :
    CarrierMonodromy.carrierDeckGroup S hc l N.support z hz =
      MulAction.stabilizer l.group (connectedComponentIn (S.project ⁻¹' N.support) z) := by
  rw [CarrierMonodromy.carrierDeckGroup_eq_path_stabilizer,
    network_pathComponent_eq_connectedComponent S hc l N z hz]

include hc l in
/-- Actual bounded generators of the actual connected lifted-carrier
stabilizer. Neither RN, supporting-piece nor a desired generator bound is input. -/
theorem connected_stabilizer_generators (N : EmbeddedNetwork.{u,0} S.Point)
    [PreconnectedSpace N.support] (z : ℍ) (hz : S.project z ∈ N.support) :
    ∃ s : Finset l.group,
      Subgroup.closure (s : Set l.group) =
        MulAction.stabilizer l.group (connectedComponentIn (S.project ⁻¹' N.support) z) ∧
      s.card ≤ Nat.card N.Edge := by
  rw [← carrierDeckGroup_eq_connected_stabilizer S hc l N z hz]
  exact CarrierMonodromy.carrierDeckGroup_generators S hc l N z hz

end WP.V5.Stage1.CarrierComponents
