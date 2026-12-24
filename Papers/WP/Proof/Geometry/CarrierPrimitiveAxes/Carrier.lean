import Papers.WP.Proof.Geometry.CarrierPrimitiveAxes.Axes
import Papers.WP.Proof.Critical.ShortConfigurationNetworkCW
import Papers.WP.Proof.Topology.FiniteGraph.CWPathConnected

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierAxes
open Set _root_.Topology
open WP.External.HyperbolicPacking WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel

variable (S : QuotientSurface.{u}) (hc : S.domain = univ)
  (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S))
  (N : EmbeddedNetwork.{u,0} S.Point) [PreconnectedSpace N.support]
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l

/-- An ORIGINAL primitive carried by the actual graph has a genuine based
conjugate period in its ACTUAL image group; the WHOLE translated positive
axis lies in the SAME based lifted carrier component. -/
theorem exists_based_primitive_axis (z : ℍ) (hz : S.project z ∈ N.support)
    (γ : C.Primitive) (hγ : C.trace γ ⊆ N.support) :
    ∃ d : l.group,
      d * axisElement S C l γ * d⁻¹ ∈ CarrierMonodromy.carrierDeckGroup S hc l N.support z hz ∧
      ∀ t : ℝ, d • (C.representative γ).axis t ∈
        pathComponentIn (S.project ⁻¹' N.support) z := by
  have hγ0 : S.project ((C.representative γ).axis 0) ∈ N.support :=
    hγ ⟨(C.representative γ).axis 0, ⟨0, rfl⟩, rfl⟩
  let : CWComplex (univ : Set N.support) := networkCW N
  let p : N.support := ⟨S.project z, hz⟩
  let q : N.support := ⟨S.project ((C.representative γ).axis 0), hγ0⟩
  obtain ⟨P⟩ := WP.Topology.FiniteGraphPI1.joined_of_cw_preconnected p q
  obtain ⟨w, F, hF⟩ := exists_carrier_path_lift S hc l N.support z hz q P
  have hw : S.project w = S.project ((C.representative γ).axis 0) :=
    (congrArg S.project F.target).symm.trans ((hF 1).trans (congrArg Subtype.val P.target))
  obtain ⟨d, hd⟩ := (CoherentLift.source_lift_projection_eq_iff S hc l
    ((C.representative γ).axis 0) w).mp hw.symm
  change d • (C.representative γ).axis 0 = w at hd
  let a : ℝ → ℍ := fun t => d • (C.representative γ).axis t
  have ha : Continuous a := (isometry_smul ℍ (d : SL(2, ℝ))).continuous.comp
    (C.representative γ).isometry.continuous
  have hK : ∀ t, S.project (a t) ∈ N.support := by
    intro t
    change S.project (d • (C.representative γ).axis t) ∈ N.support
    rw [CarrierMonodromy.source_project_smul S hc l]
    exact hγ ⟨(C.representative γ).axis t, ⟨t, rfl⟩, rfl⟩
  have hbase : JoinedIn (S.project ⁻¹' N.support) z (a 0) := by
    change JoinedIn (S.project ⁻¹' N.support) z (d • (C.representative γ).axis 0)
    rw [hd]
    refine ⟨F, fun t => ?_⟩
    change S.project (F t) ∈ N.support
    rw [hF t]
    exact (P t).property
  let g := d * axisElement S C l γ * d⁻¹
  have hp : g • a 0 = a (C.length γ) := by
    dsimp only [g, a]
    rw [mul_smul, mul_smul, inv_smul_smul, axisElement_translates]
    simp only [zero_add]
  exact ⟨d, period_mem_carrierDeckGroup S hc l N.support z hz a ha hK hbase g (C.length γ) hp,
    line_mem_pathComponent S N.support z a ha hK hbase⟩

end WP.V5.Stage1.CarrierAxes
