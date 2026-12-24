import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeConnectingOldWaists
import Papers.WP.Proof.Local.ConformalWitness.CollaredRegionAtlas
import Papers.WP.Proof.Local.ConformalWitness.ActualHandle.ActualPair

/-! The actual connecting neighborhood in (K.11) has genus zero and three
boundary components before the frontier is straightened. Both original
waist classes are retained on its true boundary. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open Set Topology
open scoped UpperHalfPlane MatrixGroups Manifold Classical

namespace WP.V5.Stage1.LeafNeighborhood
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FreeLoops
open WP.V5.Stage1.SupportRelativeCandidate WP.V5.Stage1.GeodesicNeighborhood
open WP.V5.Local.ConformalWitness WP.V5.Local.ConformalWitness.ActualHandle
open WP.Topology

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual two-vertex, three-edge neighborhood with two distinct
physical frontier circles is a compact topological pair of pants. -/
theorem moving_edge_neighborhood_pants_of_two_boundary_cycles
    (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (D : NeighborhoodData N)
    (hC : NeighborhoodSpineCollars D) (hN : IsPathConnected N.support)
    (hV : N.vertices.card = 2) (hE : Nat.card N.Edge = 3)
    (hTwo : 2 ≤ Nat.card (D.rotation.BoundaryCycle N)) :
    Nonempty (StandardOrientable.PairModel D.region {p | p.val∈frontier D.region} 0 3) := by
  let : PathConnectedSpace N.support := isPathConnected_iff_pathConnectedSpace.mp hN
  let : PathConnectedSpace D.region := RNRegion.region_pathConnected_of_graph N D
  let C := CollaredRegionAtlas.actualRegionChartedSpace N D hC
  let := C
  obtain ⟨hM,hBD⟩ := CollaredRegionAtlas.actualRegion_manifold_boundary N D hC
  obtain ⟨g,b,⟨M⟩⟩ := OrdinaryCompactClassification.compact_subsurface_classification Γ D.region D.compact hM
  have hK : Nonempty (StandardOrientable.PairModel D.region {p | p.val∈frontier D.region} g b) := by
    change Nonempty (StandardOrientable.PairModel D.region (Subtype.val ⁻¹' frontier D.region) g b)
    rw [←hBD]
    exact ⟨M⟩
  obtain ⟨K⟩ := hK
  have hb := K.boundary_components_card
  have hCard := Nat.card_congr (CollaredRegionAtlas.frontierComponentsEquiv N D)
  have hle : 2≤b := by rw [←hb,hCard]; exact hTwo
  have hEuler : StandardOrientable.singularEuler D.region = -1 := by
    rw [region_singularEuler N D,hV,hE]
    norm_num
  have he := K.singular_euler
  rw [hEuler] at he
  have hg : g=0 := by omega
  have hb' : b=3 := by omega
  exact hg ▸ hb' ▸ ⟨K⟩

/-- The genuine collar between the original two distinct physical waists
is a compact topological pair of pants. The finishing map is the
registered compact oriented subsurface classification, applied after
constructing the actual manifold and identifying its true boundary. -/
theorem moving_edge_connecting_neighborhood_planar_pair
    (F : Finset (Classes.Primitive Γ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (c d : Classes.Primitive Γ) (hcF : c ∈ F) (hdF : d ∈ F) (hcd : c ≠ d)
    (z w : ℍ) (hz : z ∈ cutOpen Γ F) (hw : w ∈ cutOpen Γ F)
    (δ ε : Γ)
    (hFrontC : axisLift Γ c δ ⊆ frontier (pieceDomain Γ F z))
    (hFrontD : axisLift Γ d ε ⊆ frontier (pieceDomain Γ F w))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection Γ (a 0) ∈ Classes.trace Γ c)
    (h₁ : OrbitSurface.projection Γ (a ℓ) ∈ Classes.trace Γ d)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉
      (Classes.trace Γ c ∪ Classes.trace Γ d) ∪
      (ambientComponentImage Γ F z ∪ ambientComponentImage Γ F w)) :
    ∃ (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (D : NeighborhoodData N)
      (i j : D.rotation.BoundaryCycle N),
      N.support = Classes.trace Γ c ∪ Classes.trace Γ d ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      i ≠ j ∧
      (FreeLoops.primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic
          (NeighborhoodData.frontierLoop N D (cycleClosedLoop N D.rotation WP.Topology.FiniteCyclicInterval.classics i)) ∧
      (FreeLoops.primitiveLoop Γ (Classes.representative Γ d)).UnorientedFreelyHomotopic
          (NeighborhoodData.frontierLoop N D (cycleClosedLoop N D.rotation WP.Topology.FiniteCyclicInterval.classics j)) ∧
      Nonempty (StandardOrientable.PairModel D.region {p | p.val∈frontier D.region} 0 3) := by
  obtain ⟨N,D,i,j,hN,hIJ,_,hi,hj,_,hC,hV,hE⟩ := moving_edge_connecting_arc_old_waist_cycles_with_cells Γ
    F hs hd c d hcF hdF hcd z w hz hw δ ε hFrontC hFrontD a ha ℓ hℓ hArc h₀ h₁ hAway
  refine ⟨N,D,i,j,hN,hIJ,hi,hj,?_⟩
  have hTr (s : Classes.Primitive Γ) : IsPathConnected (Classes.trace Γ s) := by
    change IsPathConnected (OrbitSurface.projection Γ '' Set.range (Classes.representative Γ s).axis)
    exact (isPathConnected_range (Classes.representative Γ s).isometry.continuous).image
      (OrbitSurface.continuous_projection Γ)
  have hArcConn : IsPathConnected ((OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ) :=
    ((convex_Icc (0:ℝ) ℓ).isPathConnected ⟨0,le_rfl,hℓ.le⟩).image
      ((OrbitSurface.continuous_projection Γ).comp ha.continuous)
  have hUnion : IsPathConnected N.support := by
    rw [hN,Set.union_right_comm]
    apply ((hTr c).union hArcConn ⟨_,h₀,⟨0,⟨le_rfl,hℓ.le⟩,rfl⟩⟩).union (hTr d)
    exact ⟨_,Or.inr ⟨ℓ,⟨hℓ.le,le_rfl⟩,rfl⟩,h₁⟩
  let f (t : Fin 2) := if t=0 then i else j
  have hf : Function.Injective f := by
    intro s t he
    fin_cases s <;> fin_cases t <;> simp [f,hIJ,Ne.symm hIJ] at he ⊢
  have hTwo := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fin] at hTwo
  exact moving_edge_neighborhood_pants_of_two_boundary_cycles Γ N D hC hUnion hV hE hTwo

end WP.V5.Stage1.LeafNeighborhood
