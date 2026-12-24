import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FunnelCoverArea
import Papers.WP.Proof.Geometry.ActualCylinderRelativeArea.ComponentClosure

/-! The native lift of the original domain introduces no extra boundary
multiplicity under the ordinary one-sided local connectedness of its frontier. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set Metric MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology Pointwise

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Stage1.CyclicMetric WP.V5.Stage1.QuotientH1 WP.V5.Stage1.CylinderArea

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [IsCancelSMul Γ ℍ] in
/-- An isometric sheet preserves each original preconnected subset of its ball. -/
theorem preconnected_lift_in_ball (p : ℍ) (r : ℝ)
    (hi : Isometry (fun z : ball p r => OrbitSurface.projection Γ z.val))
    (A : Set (OrbitSurface Γ)) (hA : IsPreconnected A)
    (hAB : A ⊆ ball (OrbitSurface.projection Γ p) r) :
    IsPreconnected (ball p r ∩ OrbitSurface.projection Γ ⁻¹' A) := by
  let f : ball p r → ball (OrbitSurface.projection Γ p) r := fun z =>
    ⟨OrbitSurface.projection Γ z.val, (OrbitSurface.image_ball_projection Γ p r) ▸
      (mem_image_of_mem _ z.property)⟩
  have hIsometry : Isometry f := Isometry.of_dist_eq fun z w => hi.dist_eq z w
  have hSurj : Function.Surjective f := by
    intro q
    have hq : q.val ∈ OrbitSurface.projection Γ '' ball p r := by
      rw [OrbitSurface.image_ball_projection]
      exact q.property
    obtain ⟨z, hz, he⟩ := hq
    exact ⟨⟨z, hz⟩, Subtype.ext he⟩
  let e : ball p r ≃ᵢ ball (OrbitSurface.projection Γ p) r :=
    ⟨Equiv.ofBijective f ⟨hIsometry.injective, hSurj⟩, hIsometry⟩
  let ι : A → ball (OrbitSurface.projection Γ p) r := fun a => ⟨a.val, hAB a.property⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let k : A → ℍ := Subtype.val ∘ e.symm ∘ ι
  have hk : Continuous k := continuous_subtype_val.comp (e.symm.continuous.comp hι)
  let : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hA
  have hRange : range k = ball p r ∩ OrbitSurface.projection Γ ⁻¹' A := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨(e.symm (ι a)).property, ?_⟩
      have he := congrArg Subtype.val (e.apply_symm_apply (ι a))
      change OrbitSurface.projection Γ (k a) = a.val at he
      change OrbitSurface.projection Γ (k a) ∈ A
      rw [he]
      exact a.property
    · rintro ⟨hz, hA⟩
      let p' : ball p r := ⟨z, hz⟩
      let a : A := ⟨OrbitSurface.projection Γ z, hA⟩
      have he : e p' = ι a := rfl
      refine ⟨a, ?_⟩
      change (e.symm (ι a)).val = z
      rw [← he, e.symm_apply_apply]
  rw [← hRange]
  exact isPreconnected_range hk

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- An actual lift component has no old frontier point lying over the
interior of the original domain. -/
theorem original_domain_upstairs_frontier_subset
    (Ω : Set (OrbitSurface Γ)) (hΩ : IsOpen Ω) (x : ℍ) :
    frontier (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' Ω) x) ⊆
      OrbitSurface.projection Γ ⁻¹' frontier Ω := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let U := OrbitSurface.projection Γ ⁻¹' Ω
  let W := connectedComponentIn U x
  have hU : IsOpen U := hΩ.preimage (OrbitSurface.continuous_projection Γ)
  have hW : IsOpen W := hU.connectedComponentIn
  intro z hz
  change z ∈ frontier W at hz
  rw [hW.frontier_eq] at hz
  have hSub : W ⊆ OrbitSurface.projection Γ ⁻¹' closure Ω :=
    (connectedComponentIn_subset _ _).trans (preimage_mono subset_closure)
  have hzClos : z ∈ OrbitSurface.projection Γ ⁻¹' closure Ω :=
    closure_minimal hSub (isClosed_closure.preimage (OrbitSurface.continuous_projection Γ)) hz.1
  change OrbitSurface.projection Γ z ∈ frontier Ω
  rw [hΩ.frontier_eq]
  exact ⟨hzClos, fun hIn =>
    hz.2 (closure_connectedComponentIn_inter_subset U x ⟨hz.1, hIn⟩)⟩

/-- The same original domain lift's boundary has no duplicate sheets, as
follows from its locally connected one-sided slices. The hypothesis is a
local form of ordinary smooth-boundary regularity. -/
theorem original_domain_upstairs_frontier_fibres
    (Ω : Set (OrbitSurface Γ)) (hΩ : IsOpen Ω)
    (hNear : ∀ p ∈ frontier Ω, ∀ V₀ ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V))
    (x : ℍ) :
    let W := connectedComponentIn (OrbitSurface.projection Γ ⁻¹' Ω) x
    ∀ z ∈ frontier W, ∀ w ∈ frontier W,
      OrbitSurface.projection Γ z = OrbitSurface.projection Γ w →
      OrbitSurface.projection (componentGroup Γ Ω x) z =
        OrbitSurface.projection (componentGroup Γ Ω x) w := by
  let W := connectedComponentIn (OrbitSurface.projection Γ ⁻¹' Ω) x
  change ∀ z ∈ frontier W, ∀ w ∈ frontier W,
    OrbitSurface.projection Γ z = OrbitSurface.projection Γ w →
    OrbitSurface.projection (componentGroup Γ Ω x) z =
      OrbitSurface.projection (componentGroup Γ Ω x) w
  intro z hz w hw heqw
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp heqw
  let p := OrbitSurface.projection Γ z
  have hp : p ∈ frontier Ω := original_domain_upstairs_frontier_subset Γ Ω hΩ x hz
  obtain ⟨r, hr, hi⟩ := OrbitSurface.exists_ball_projection_isometry Γ z
  obtain ⟨V, hV, hVB, hConn⟩ := hNear p hp (ball p r) (ball_mem_nhds p hr)
  let N := ball z r ∩ OrbitSurface.projection Γ ⁻¹' V
  have hN : N ∈ 𝓝 z := inter_mem (ball_mem_nhds z hr)
    ((OrbitSurface.continuous_projection Γ).continuousAt.preimage_mem_nhds hV)
  have hγN : (fun u : ℍ => γ • u) '' N ∈ 𝓝 w := by
    rw [← hγ]
    exact (Homeomorph.smul (γ : SL(2, ℝ))).isOpenMap.image_mem_nhds hN
  obtain ⟨a, haN, haW⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hz) N hN
  obtain ⟨_, ⟨b, hbN, rfl⟩, hbW⟩ :=
    mem_closure_iff_nhds.mp (frontier_subset_closure hw) _ hγN
  have haΩ : OrbitSurface.projection Γ a ∈ Ω := by
    change a ∈ OrbitSurface.projection Γ ⁻¹' Ω
    exact connectedComponentIn_subset _ _ haW
  have hbΩ : OrbitSurface.projection Γ b ∈ Ω := by
    have hb : OrbitSurface.projection Γ (γ • b) ∈ Ω := by
      change γ • b ∈ OrbitSurface.projection Γ ⁻¹' Ω
      exact connectedComponentIn_subset _ _ hbW
    rwa [OrbitSurface.projection_smul] at hb
  let P := ball z r ∩ OrbitSurface.projection Γ ⁻¹' (Ω ∩ V)
  have haP : a ∈ P := ⟨haN.1, haΩ, haN.2⟩
  have hbP : b ∈ P := ⟨hbN.1, hbΩ, hbN.2⟩
  have hP : IsPreconnected P := preconnected_lift_in_ball Γ z r hi (Ω ∩ V) hConn
    (inter_subset_right.trans hVB)
  have hbWin : b ∈ W := by
    have hbComp := hP.subset_connectedComponentIn haP
      (show P ⊆ OrbitSurface.projection Γ ⁻¹' Ω from inter_subset_right.trans (preimage_mono inter_subset_left))
      hbP
    change b ∈ connectedComponentIn (OrbitSurface.projection Γ ⁻¹' Ω) x
    rw [connectedComponentIn_eq haW]
    exact hbComp
  have hγH : (γ : SL(2, ℝ)) ∈ componentGroup Γ Ω x :=
    Subgroup.mem_map.mpr ⟨γ, mem_component_stabilizer_of_point Γ Ω x γ b hbWin hbW, rfl⟩
  exact (OrbitSurface.projection_eq_iff _ _ _).mpr ⟨⟨γ, hγH⟩, hγ⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
