import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.FiniteExteriorComponents
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ComponentRegion

/-! A physical cuff contact identifies a unique actual complementary component. -/

noncomputable section

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FGCore

open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

variable {X : Type*} [TopologicalSpace X]

/-- Two exterior components with the same physical frontier contact are
identical when that contact admits an actual half-plane chart. -/
theorem exterior_component_eq_of_shared_contact
    {K : Set X} {q x y : X}
    (hx : q ∈ closure (connectedComponentIn Kᶜ x))
    (hy : q ∈ closure (connectedComponentIn Kᶜ y))
    (e : OpenPartialHomeomorph X ℂ) (hqe : q ∈ e.source) (heq : e q = 0)
    (hK : ∀ t ∈ e.source, t ∈ K ↔ 0 ≤ (e t).im) :
    connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ y := by
  obtain ⟨U,hU,hqU,hC⟩ := connected_exterior_neighborhood e hqe heq hK
  obtain ⟨s,hsU,hsX⟩ := _root_.mem_closure_iff.mp hx U hU hqU
  obtain ⟨t,htU,htY⟩ := _root_.mem_closure_iff.mp hy U hU hqU
  have htK : t ∈ Kᶜ := connectedComponentIn_subset _ _ htY
  have hsK : s ∈ Kᶜ := connectedComponentIn_subset _ _ hsX
  have hST := hC.isPreconnected.subset_connectedComponentIn ⟨hsU,hsK⟩ inter_subset_right
    (show t ∈ U ∩ Kᶜ from ⟨htU,htK⟩)
  have hxEq := connectedComponentIn_eq hsX
  have hyEq := connectedComponentIn_eq htY
  have hstEq := connectedComponentIn_eq hST
  exact hxEq.trans (hstEq.trans hyEq.symm)

variable (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ]

/-- The actual projection lifts a frontier chart to a chart on the actual
preimage of the same original carrier. -/
theorem preimage_carrier_halfplane_chart
    (K : Set (OrbitSurface D)) (z : ℍ)
    (e : OpenPartialHomeomorph (OrbitSurface D) ℂ)
    (hSource : OrbitSurface.projection D z ∈ e.source)
    (hCenter : e (OrbitSurface.projection D z) = 0)
    (hK : ∀ t ∈ e.source, t ∈ K ↔ 0 ≤ (e t).im) :
    ∃ E : OpenPartialHomeomorph ℍ ℂ,
      z ∈ E.source ∧ E z = 0 ∧
        ∀ t ∈ E.source, t ∈ OrbitSurface.projection D ⁻¹' K ↔ 0 ≤ (E t).im := by
  let p := (OrbitSurface.projection_isCoveringMap D).isLocalHomeomorph
  let i := p.localInverseAt z
  let E := i.symm.trans e
  have hi : z ∈ i.target := p.self_mem_localInverseAt_target
  have hp (w : ℍ) : i.symm w = OrbitSurface.projection D w :=
    congrFun (p.localInverseAt_symm z) w
  refine ⟨E,?_ ,?_ ,?_⟩
  · refine ⟨hi,?_⟩
    change i.symm z ∈ e.source
    rwa [hp]
  · change e (i.symm z) = 0
    rwa [hp]
  · intro t ht
    change OrbitSurface.projection D t ∈ K ↔ 0 ≤ (e (i.symm t)).im
    rw [hp]
    exact hK _ (hp t ▸ ht.2)

/-- On an open actual complement, one genuine upstairs component projects
onto the whole genuine downstairs component of its basepoint. -/
theorem projection_image_open_connectedComponentIn
    (W : Set (OrbitSurface D)) (hW : IsOpen W) (z : ℍ) (hz : OrbitSurface.projection D z ∈ W) :
    OrbitSurface.projection D '' connectedComponentIn (OrbitSurface.projection D ⁻¹' W) z =
      connectedComponentIn W (OrbitSurface.projection D z) := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (OrbitSurface D) :=
    (OrbitSurface.isOpenQuotientMap_projection D).isQuotientMap.locallyPathConnectedSpace
  let V := connectedComponentIn W (OrbitSurface.projection D z)
  have hVO : IsOpen V := hW.connectedComponentIn
  have hVC : IsConnected V := isConnected_connectedComponentIn_iff.mpr hz
  let : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp
    (hVO.isConnected_iff_isPathConnected.mp hVC)
  have hzV : OrbitSurface.projection D z ∈ V := mem_connectedComponentIn hz
  let A := connectedComponentIn (OrbitSurface.projection D ⁻¹' W) z
  have hIm : OrbitSurface.projection D '' A ⊆ V := by
    have hUp := ContinuousOn.image_connectedComponentIn_subset
      ((OrbitSurface.continuous_projection D).continuousOn :
        ContinuousOn (OrbitSurface.projection D) (OrbitSurface.projection D ⁻¹' W))
      (show z ∈ OrbitSurface.projection D ⁻¹' W from hz)
    exact hUp.trans (connectedComponentIn_mono _ (image_preimage_subset _ _))
  have hA : A ⊆ OrbitSurface.projection D ⁻¹' V :=
    fun x hx => hIm ⟨x,hx,rfl⟩
  have hEq : A = connectedComponentIn (OrbitSurface.projection D ⁻¹' V) z := by
    apply le_antisymm
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hz) hA
    · exact connectedComponentIn_mono z
        (preimage_mono (connectedComponentIn_subset W (OrbitSurface.projection D z)))
  change OrbitSurface.projection D '' A = V
  rw [hEq]
  exact WP.V5.Stage1.CyclicMetric.component_image_eq_region D V z hzV

end WP.V5.Stage1.FGCore
