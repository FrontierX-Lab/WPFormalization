import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ComponentArea
import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.CyclicImage
import Papers.WP.Proof.Topology.Clutching.PuncturedLoopClassification
import Mathlib.Analysis.Complex.Convex

/-! The original open annulus lifts homeomorphically into the true complete
cyclic subgroup quotient, with exact original area on every measurable piece. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel Axial.CyclicCoordinates
open WP.V5.Stage1.CyclicMetric WP.V5.Stage1.CyclicFaces WP.ComplexPhaseHomotopy

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem puncturedPlane_pathConnected : PathConnectedSpace PuncturedComplex :=
  (unitsHomeomorphNeZero (G₀ := ℂ)).surjective.pathConnectedSpace
    (unitsHomeomorphNeZero (G₀ := ℂ)).continuous

private theorem puncturedPlane_pi1_isCyclic (x : PuncturedComplex) :
    IsCyclic (FundamentalGroup PuncturedComplex x) := by
  let : PathConnectedSpace PuncturedComplex := puncturedPlane_pathConnected
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected nonzeroOne x).isCyclic.mp
    (puncturedFundamentalGroupEquiv.isCyclic.mpr inferInstance)

/-- Any open annulus has a cyclic literal connected-component stabilizer in
its actual original deck group. The cyclic group can be trivial. -/
theorem actual_annular_componentGroup_eq_zpowers
    (U : Set (OrbitSurface Γ)) (e : PuncturedComplex ≃ₜ U)
    (x : ℍ) (hx : OrbitSurface.projection Γ x ∈ U) :
    ∃ a : Γ, componentGroup Γ U x = Subgroup.zpowers (a : SL(2, ℝ)) := by
  let : LocallyPathConnectedSpace PuncturedComplex :=
    IsOpen.locallyPathConnectedSpace (isOpen_compl_singleton (x := (0 : ℂ)))
  let : LocallyPathConnectedSpace U := e.locallyPathConnectedSpace
  let : IsCyclic (FundamentalGroup U ⟨OrbitSurface.projection Γ x, hx⟩) :=
    cyclic_fundamentalGroup_of_homotopyEquiv e.symm.toHomotopyEquiv puncturedPlane_pi1_isCyclic _
  obtain ⟨a, ha⟩ := subregionDeckGroup_eq_zpowers_of_cyclic_pi1 Γ U x hx
  refine ⟨a, ?_⟩
  unfold componentGroup
  rw [← subregionDeckGroup_eq_connected_stabilizer Γ U x hx, ha, MonoidHom.map_zpowers]
  rfl

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem actual_subgroup_inclusion_isOpenMap
    (H : Subgroup SL(2, ℝ)) (hH : H ≤ Γ) :
    IsOpenMap (SubgroupLoops.inclusion H Γ hH) := by
  intro B hB
  have hImage : SubgroupLoops.inclusion H Γ hH '' B =
      OrbitSurface.projection Γ '' (OrbitSurface.projection H ⁻¹' B) := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective H q
      exact ⟨z, hq, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨OrbitSurface.projection H z, hz, rfl⟩
  rw [hImage]
  exact (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
    (hB.preimage (OrbitSurface.continuous_projection H))

/-- The lifted component of a path-connected open region injects onto that
region by the canonical subgroup inclusion, preserving restricted area. -/
theorem actual_pathConnected_component_openHomeomorph_area
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) [PathConnectedSpace U]
    (x : ℍ) (hx : OrbitSurface.projection Γ x ∈ U) :
    let H := componentGroup Γ U x
    let W := connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x
    let A := OrbitSurface.projection H '' W
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le _ Γ (componentGroup_le Γ U x)
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le _ Γ (componentGroup_le Γ U x)
    let f := SubgroupLoops.inclusion H Γ (componentGroup_le Γ U x)
    IsOpen A ∧ (∃ eA : A ≃ₜ U, ∀ y : A, (eA y).val = f y.val) ∧
      MeasurePreserving f ((OrbitSurface.area H).restrict A) ((OrbitSurface.area Γ).restrict U) := by
  intro H W A f
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le _ Γ (componentGroup_le Γ U x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le _ Γ (componentGroup_le Γ U x)
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyConnectedSpace ℍ := inferInstance
  have hW : IsOpen W := (hU.preimage (OrbitSurface.continuous_projection Γ)).connectedComponentIn
  have hA : IsOpen A := (OrbitSurface.isOpenQuotientMap_projection H).isOpenMap _ hW
  have hUimage : f '' A = U := inclusion_image_component_eq_region Γ U x hx
  have hm (q : OrbitSurface H) (hq : q ∈ A) : f q ∈ U := hUimage ▸ mem_image_of_mem _ hq
  have hInj : InjOn f A := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    exact (component_projection_eq_iff Γ U x z w hz hw).mpr h
  let fA : A → U := Subtype.map f hm
  have hfC : Continuous fA := f.continuous.subtype_map hm
  have hfO : IsOpenMap fA := (actual_subgroup_inclusion_isOpenMap Γ H _).subtype_map hA hm
  have hfB : Function.Bijective fA := by
    refine ⟨fun p q he => Subtype.ext (hInj p.property q.property (congrArg Subtype.val he)), ?_⟩
    intro q
    have hq : q.val ∈ f '' A := by
      rw [hUimage]
      exact q.property
    obtain ⟨a, ha, he⟩ := hq
    exact ⟨⟨a, ha⟩, Subtype.ext he⟩
  refine ⟨hA, ⟨(Equiv.ofBijective fA hfB).toHomeomorphOfContinuousOpen hfC hfO, fun _ => rfl⟩,
    f.continuous.measurable, ?_⟩
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply f.continuous.measurable hB, Measure.restrict_apply (f.continuous.measurable hB),
    Measure.restrict_apply hB]
  have hMeas : MeasurableSet (f ⁻¹' B ∩ A) := (f.continuous.measurable hB).inter hA.measurableSet
  have hSub : f ⁻¹' B ∩ A ⊆ A := inter_subset_right
  have hArea := inclusion_component_area_image Γ U x (f ⁻¹' B ∩ A) hMeas hSub
  rw [← hArea, image_preimage_inter, hUimage]

/-- The exact actual lifted component injects onto its original annular
region by the canonical inclusion, and the restricted area is preserved. -/
theorem actual_annular_component_openHomeomorph_area
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (e : PuncturedComplex ≃ₜ U)
    (x : ℍ) (hx : OrbitSurface.projection Γ x ∈ U) :
    let H := componentGroup Γ U x
    let W := connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x
    let A := OrbitSurface.projection H '' W
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le _ Γ (componentGroup_le Γ U x)
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le _ Γ (componentGroup_le Γ U x)
    let f := SubgroupLoops.inclusion H Γ (componentGroup_le Γ U x)
    IsOpen A ∧ (∃ eA : A ≃ₜ U, ∀ y : A, (eA y).val = f y.val) ∧
      MeasurePreserving f ((OrbitSurface.area H).restrict A) ((OrbitSurface.area Γ).restrict U) := by
  let : PathConnectedSpace PuncturedComplex := puncturedPlane_pathConnected
  let : PathConnectedSpace U := e.surjective.pathConnectedSpace e.continuous
  exact actual_pathConnected_component_openHomeomorph_area Γ U hU x hx

end WP.V5.Spectral.Classical
