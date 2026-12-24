import Papers.WP.Proof.Spectral.Classical.ActualAnnularCoverGeometry
import Papers.WP.Proof.Spectral.Classical.ActualCyclicQuarter
import Papers.WP.Proof.Spectral.ActualCuspSubquarter.CutoffProduct

/-! A compactly supported test in a literal open annulus is transplanted
through the true cyclic subgroup quotient with its exact gradient and mass. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ContDiff

namespace WP.V5.Spectral.Classical

open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar WP.V5.Stage1.CyclicMetric
open WP.Geometry.HyperbolicModel WP.ComplexPhaseHomotopy

attribute [local instance] Classical.propDecidable

private theorem actual_eq_cyclic_compact_rayleigh_quarter
    (H : Subgroup SL(2, ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    (g : SL(2, ℝ)) (hEq : H = Subgroup.zpowers g)
    (u : ActualPDE.Surface H → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable H u)
    (hK : HasCompactSupport u) :
    let u₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift H u) UpperHalfPlane.upperHalfPlaneSet :=
      hu.1.of_le (by simp)
    (1 / 4 : ℝ) * (∫ q, ‖u q‖ ^ 2 ∂OrbitSurface.area H) ≤
      ∫ q, complexSurfaceGradientDensity H u u₁ q ∂OrbitSurface.area H := by
  subst H
  exact actual_cyclic_compact_rayleigh_quarter g u hu hK

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A compact smooth test on a path-connected region is transplanted to the
actual component-subgroup quotient with exactly the same mass and energy. -/
theorem actual_pathConnected_region_compact_smooth_transplant
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) [PathConnectedSpace U]
    (x : ℍ) (hxU : OrbitSurface.projection Γ x ∈ U)
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (huK : HasCompactSupport u) (huU : tsupport u ⊆ U) :
    let H := componentGroup Γ U x
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ (componentGroup_le Γ U x)
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ (componentGroup_le Γ U x)
    let A := OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x
    let f := SubgroupLoops.inclusion H Γ (componentGroup_le Γ U x)
    let u₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet :=
      hu.1.of_le (by simp)
    ∃ (v : ActualPDE.Surface H → ℂ) (hv : ActualPDE.IsSmoothSquareIntegrable H v),
      HasCompactSupport v ∧
      (∀ q, v q = if q ∈ A then u (f q) else 0) ∧
      (∫ q, ‖v q‖ ^ 2 ∂OrbitSurface.area H) = (∫ q, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) ∧
      (∫ q, complexSurfaceGradientDensity H v (hv.1.of_le (by simp)) q ∂OrbitSurface.area H) =
        ∫ q, complexSurfaceGradientDensity Γ u u₁ q ∂OrbitSurface.area Γ := by
  classical
  intro H A f u₁
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ (componentGroup_le Γ U x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ (componentGroup_le Γ U x)
  obtain ⟨hA, ⟨eA, heA⟩, hMP⟩ :=
    actual_pathConnected_component_openHomeomorph_area Γ U hU x hxU
  let v (q : OrbitSurface H) := if q ∈ A then u (f q) else 0
  let S : Set U := Subtype.val ⁻¹' tsupport u
  have hS : IsCompact S := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [show Subtype.val '' S = tsupport u from image_preimage_eq_of_subset (by simpa using huU)]
    exact huK.isCompact
  let T : Set (OrbitSurface H) := Subtype.val '' (eA.symm '' S)
  have hT : IsCompact T := (hS.image eA.symm.continuous).image continuous_subtype_val
  have hTA : T ⊆ A := by rintro _ ⟨p, _, rfl⟩; exact p.property
  have hvT : tsupport v ⊆ T := by
    apply closure_minimal _ hT.isClosed
    intro q hq
    have hqA : q ∈ A := by
      by_contra h
      exact hq (ite_eq_right h)
    let p : A := ⟨q, hqA⟩
    have hpS : eA p ∈ S := by
      change (eA p).val ∈ tsupport u
      rw [heA]
      apply subset_tsupport
      exact fun hz => hq ((ite_eq_left hqA).trans hz)
    exact ⟨p, ⟨eA p, hpS, eA.symm_apply_apply p⟩, rfl⟩
  have hvK : HasCompactSupport v := hT.of_isClosed_subset (isClosed_tsupport v) hvT
  have hLoc (z : ℍ) (hz : OrbitSurface.projection H z ∈ A) :
      ActualPDE.zeroExtendedLift H v =ᶠ[𝓝 (z : ℂ)] ActualPDE.zeroExtendedLift Γ u := by
    let V := OrbitSurface.projection H ⁻¹' A
    have hV : IsOpen V := hA.preimage (OrbitSurface.continuous_projection H)
    have hO := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hV
    filter_upwards [hO.mem_nhds (mem_image_of_mem UpperHalfPlane.coe hz)] with p hp
    obtain ⟨y, hy, rfl⟩ := hp
    rw [show ActualPDE.zeroExtendedLift H v (y : ℂ) = v (OrbitSurface.projection H y) from
      dite_eq_left y.im_pos, show ActualPDE.zeroExtendedLift Γ u (y : ℂ) = u (OrbitSurface.projection Γ y) from
      dite_eq_left y.im_pos]
    have hyA : OrbitSurface.projection H y ∈ A := hy
    simp only [v, ite_eq_left hyA, f, SubgroupLoops.inclusion_projection]
  have hZero (z : ℍ) (hz : OrbitSurface.projection H z ∉ T) :
      ActualPDE.zeroExtendedLift H v =ᶠ[𝓝 (z : ℂ)] 0 := by
    let V := OrbitSurface.projection H ⁻¹' Tᶜ
    have hV : IsOpen V := hT.isClosed.isOpen_compl.preimage (OrbitSurface.continuous_projection H)
    have hO := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hV
    filter_upwards [hO.mem_nhds (mem_image_of_mem UpperHalfPlane.coe hz)] with p hp
    obtain ⟨y, hy, rfl⟩ := hp
    rw [show ActualPDE.zeroExtendedLift H v (y : ℂ) = v (OrbitSurface.projection H y) from
      dite_eq_left y.im_pos]
    change v (OrbitSurface.projection H y) = 0
    exact image_eq_zero_of_notMem_tsupport (fun h => hy (hvT h))
  have hv : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift H v) UpperHalfPlane.upperHalfPlaneSet := by
    intro w hw
    let z : ℍ := ⟨w, hw⟩
    have hW := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw
    by_cases hz : OrbitSurface.projection H z ∈ A
    · exact ((hu.1.contDiffAt hW).congr_of_eventuallyEq (hLoc z hz)).contDiffWithinAt
    · exact ((contDiffAt_const : ContDiffAt ℝ ∞ (0 : ℂ → ℂ) w).congr_of_eventuallyEq
        (hZero z (fun h => hz (hTA h)))).contDiffWithinAt
  have hvC : Continuous v := (OrbitSurface.continuous_iff H v).mpr
    ((hv.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun z : ℍ => z.im_pos)).congr (fun z => dite_eq_left z.im_pos))
  let hvL : ActualPDE.IsSmoothSquareIntegrable H v := ⟨hv, hvC.memLp_of_hasCompactSupport hvK⟩
  let v₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift H v) UpperHalfPlane.upperHalfPlaneSet :=
    hv.of_le (by simp)
  let E := complexSurfaceGradientDensity Γ u u₁
  let F := complexSurfaceGradientDensity H v v₁
  have hF (q : OrbitSurface H) (hq : q ∈ A) : F q = E (f q) := by
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective H q
    change complexSurfaceGradientDensity H v v₁ (OrbitSurface.projection H z) =
      complexSurfaceGradientDensity Γ u u₁ (OrbitSurface.projection Γ z)
    rw [complexSurfaceGradientDensity_projection, complexSurfaceGradientDensity_projection,
      (hLoc z hq).fderiv_eq]
  have hMove {b : OrbitSurface Γ → ℝ} (hb : Continuous b) :
      (∫ q in A, b (f q) ∂OrbitSurface.area H) = ∫ q in U, b q ∂OrbitSurface.area Γ := by
    rw [← hMP.map_eq, integral_map hMP.measurable.aemeasurable hb.aestronglyMeasurable]
  have hvMass : (∫ q, ‖v q‖ ^ 2 ∂OrbitSurface.area H) = ∫ q, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ := by
    calc
      _ = ∫ q in A, ‖v q‖ ^ 2 ∂OrbitSurface.area H := by
        symm
        apply setIntegral_eq_integral_of_ae_compl_eq_zero
        exact Eventually.of_forall fun q hq => by simp [v, hq]
      _ = ∫ q in A, ‖u (f q)‖ ^ 2 ∂OrbitSurface.area H := by
        apply setIntegral_congr_fun hA.measurableSet
        intro q hq
        simp only [v, ite_eq_left (show q ∈ A from hq)]
      _ = ∫ q in U, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ := by
        have hUc : Continuous u := (OrbitSurface.continuous_iff Γ u).mpr
          ((hu.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
            (fun z : ℍ => z.im_pos)).congr (fun z => dite_eq_left z.im_pos))
        exact hMove (b := fun q => ‖u q‖ ^ 2) (hUc.norm.pow 2)
      _ = _ := by
        apply setIntegral_eq_integral_of_ae_compl_eq_zero
        exact Eventually.of_forall fun q hq => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hq (huU h)), norm_zero]
          norm_num
  have hvEnergy : (∫ q, F q ∂OrbitSurface.area H) = ∫ q, E q ∂OrbitSurface.area Γ := by
    calc
      _ = ∫ q in A, F q ∂OrbitSurface.area H := by
        symm
        apply setIntegral_eq_integral_of_ae_compl_eq_zero
        exact Eventually.of_forall (fun q hq =>
          ActualOperator.complexSurfaceGradientDensity_eq_zero_of_notMem_tsupport H v v₁ q
            (fun h => hq (hTA (hvT h))))
      _ = ∫ q in A, E (f q) ∂OrbitSurface.area H := setIntegral_congr_fun hA.measurableSet hF
      _ = ∫ q in U, E q ∂OrbitSurface.area Γ := hMove (continuous_complexSurfaceGradientDensity Γ u u₁)
      _ = _ := by
        apply setIntegral_eq_integral_of_ae_compl_eq_zero
        exact Eventually.of_forall (fun q hq =>
          ActualOperator.complexSurfaceGradientDensity_eq_zero_of_notMem_tsupport Γ u u₁ q
            (fun h => hq (huU h)))
  exact ⟨v, hvL, hvK, fun _ => rfl, hvMass, hvEnergy⟩

/-- A path-connected region with cyclic ambient deck group has the exact
quarter Dirichlet lower bound for its actual compact smooth tests. -/
theorem actual_cyclic_region_compact_rayleigh_quarter
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) [PathConnectedSpace U]
    (x : ℍ) (hxU : OrbitSurface.projection Γ x ∈ U)
    (g : SL(2, ℝ)) (hg : componentGroup Γ U x = Subgroup.zpowers g)
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (huK : HasCompactSupport u) (huU : tsupport u ⊆ U) :
    let u₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet :=
      hu.1.of_le (by simp)
    (1 / 4 : ℝ) * (∫ q, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) ≤
      ∫ q, complexSurfaceGradientDensity Γ u u₁ q ∂OrbitSurface.area Γ := by
  intro u₁
  let H := componentGroup Γ U x
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ (componentGroup_le Γ U x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ (componentGroup_le Γ U x)
  obtain ⟨v,hv,hvK,_,hMass,hEnergy⟩ :=
    actual_pathConnected_region_compact_smooth_transplant Γ U hU x hxU u hu huK huU
  have hRay := actual_eq_cyclic_compact_rayleigh_quarter H g hg v hv hvK
  change (1 / 4 : ℝ) * (∫ q, ‖v q‖ ^ 2 ∂OrbitSurface.area H) ≤
    ∫ q, complexSurfaceGradientDensity H v (hv.1.of_le (by simp)) q ∂OrbitSurface.area H at hRay
  rw [hMass,hEnergy] at hRay
  exact hRay

/-- The exact quarter bound holds for actual compact smooth Dirichlet tests
supported inside an open annulus in the original complete quotient. -/
theorem actual_annular_compact_rayleigh_quarter
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (ann : PuncturedComplex ≃ₜ U)
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (huK : HasCompactSupport u) (huU : tsupport u ⊆ U) :
    let u₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet :=
      hu.1.of_le (by simp)
    (1 / 4 : ℝ) * (∫ q, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) ≤
      ∫ q, complexSurfaceGradientDensity Γ u u₁ q ∂OrbitSurface.area Γ := by
  let : PathConnectedSpace PuncturedComplex :=
    (unitsHomeomorphNeZero (G₀ := ℂ)).surjective.pathConnectedSpace
      (unitsHomeomorphNeZero (G₀ := ℂ)).continuous
  let : PathConnectedSpace U := ann.surjective.pathConnectedSpace ann.continuous
  obtain ⟨x,hx⟩ := OrbitSurface.projection_surjective Γ (ann nonzeroOne).val
  have hxU : OrbitSurface.projection Γ x ∈ U := hx.symm ▸ (ann nonzeroOne).property
  obtain ⟨g,hg⟩ := actual_annular_componentGroup_eq_zpowers Γ U ann x hxU
  exact actual_cyclic_region_compact_rayleigh_quarter Γ U hU x hxU (g : SL(2, ℝ)) hg u hu huK huU

end WP.V5.Spectral.Classical
