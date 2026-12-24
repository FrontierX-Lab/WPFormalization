import Papers.WP.Proof.Spectral.Classical.ActualAnnularDirichletQuarter

/-! The sharp exterior Dirichlet estimate is the sum of the actual annular
estimates, since the supports split in the disjoint open regions. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Function
open scoped UpperHalfPlane MatrixGroups Topology ContDiff

namespace WP.V5.Spectral.Classical

open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.ComplexPhaseHomotopy

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A compact smooth test supported in a finite disjoint union of actual
open annuli satisfies the quarter Rayleigh estimate on the original quotient. -/
theorem actual_compact_annular_exterior_rayleigh_quarter
    {I : Type*} [Fintype I] (U : I → Set (OrbitSurface Γ))
    (hOpen : ∀ i, IsOpen (U i)) (hDisj : Pairwise (Disjoint on U))
    (hAnn : ∀ i, Nonempty (PuncturedComplex ≃ₜ U i))
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (huK : HasCompactSupport u) (huU : tsupport u ⊆ ⋃ i, U i) :
    let u₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet :=
      hu.1.of_le (by simp)
    (1 / 4 : ℝ) * (∫ q, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) ≤
      ∫ q, complexSurfaceGradientDensity Γ u u₁ q ∂OrbitSurface.area Γ := by
  classical
  intro u₁
  let E := complexSurfaceGradientDensity Γ u u₁
  let m (q : OrbitSurface Γ) := ‖u q‖ ^ 2
  have hLocal (i : I) :
      (1 / 4 : ℝ) * (∫ q in U i, m q ∂OrbitSurface.area Γ) ≤ ∫ q in U i, E q ∂OrbitSurface.area Γ := by
    let W := ⋃ j : {j : I // j ≠ i}, U j.val
    have hW : IsOpen W := isOpen_iUnion (fun j => hOpen j.val)
    let K := tsupport u ∩ Wᶜ
    have hK : IsCompact K := huK.isCompact.inter_right hW.isClosed_compl
    have hKU : K ⊆ U i := by
      intro q hq
      obtain ⟨j, hj⟩ := mem_iUnion.mp (huU hq.1)
      by_cases hji : j = i
      · exact hji ▸ hj
      · exact (hq.2 (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)).elim
    let v := (U i).indicator u
    have hvK : tsupport v ⊆ K := by
      apply closure_minimal _ hK.isClosed
      intro q hq
      by_cases hqi : q ∈ U i
      · refine ⟨subset_tsupport u (fun he => hq (by simp [v, hqi, he])), ?_⟩
        intro hqW
        obtain ⟨j, hj⟩ := mem_iUnion.mp hqW
        exact Set.disjoint_left.mp (hDisj j.property) hj hqi
      · exact (hq (by simp [v, hqi])).elim
    have hvCompact : HasCompactSupport v := hK.of_isClosed_subset (isClosed_tsupport v) hvK
    have hvU := hvK.trans hKU
    have hNear (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ U i) :
        ActualPDE.zeroExtendedLift Γ v =ᶠ[𝓝 (z : ℂ)] ActualPDE.zeroExtendedLift Γ u := by
      have hO := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
        ((hOpen i).preimage (OrbitSurface.continuous_projection Γ))
      filter_upwards [hO.mem_nhds (mem_image_of_mem UpperHalfPlane.coe hz)] with q hq
      obtain ⟨y, hy, rfl⟩ := hq
      rw [show ActualPDE.zeroExtendedLift Γ v (y : ℂ) = v (OrbitSurface.projection Γ y) from
        dite_eq_left y.im_pos, show ActualPDE.zeroExtendedLift Γ u (y : ℂ) = u (OrbitSurface.projection Γ y) from
        dite_eq_left y.im_pos]
      exact Set.indicator_of_mem (show OrbitSurface.projection Γ y ∈ U i from hy) u
    have hZero (z : ℍ) (hz : OrbitSurface.projection Γ z ∉ U i) :
        ActualPDE.zeroExtendedLift Γ v =ᶠ[𝓝 (z : ℂ)] 0 := by
      have hO := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
        ((isClosed_tsupport v).isOpen_compl.preimage (OrbitSurface.continuous_projection Γ))
      have hz' : OrbitSurface.projection Γ z ∈ (tsupport v)ᶜ := fun h => hz (hvU h)
      filter_upwards [hO.mem_nhds (mem_image_of_mem UpperHalfPlane.coe hz')] with q hq
      obtain ⟨y, hy, rfl⟩ := hq
      rw [show ActualPDE.zeroExtendedLift Γ v (y : ℂ) = v (OrbitSurface.projection Γ y) from
        dite_eq_left y.im_pos]
      exact image_eq_zero_of_notMem_tsupport hy
    have hvS : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ v) UpperHalfPlane.upperHalfPlaneSet := by
      intro w hw
      let z : ℍ := ⟨w, hw⟩
      by_cases h : OrbitSurface.projection Γ z ∈ U i
      · have hC := hu.1.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw)
        exact (hC.congr_of_eventuallyEq (hNear z h)).contDiffWithinAt
      · exact ((contDiffAt_const : ContDiffAt ℝ ∞ (0 : ℂ → ℂ) w).congr_of_eventuallyEq
          (hZero z h)).contDiffWithinAt
    have hvC : Continuous v := (OrbitSurface.continuous_iff Γ v).mpr
      ((hvS.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
        (fun z : ℍ => z.im_pos)).congr (fun z => dite_eq_left z.im_pos))
    let hv : ActualPDE.IsSmoothSquareIntegrable Γ v := ⟨hvS, hvC.memLp_of_hasCompactSupport hvCompact⟩
    let v₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ v) UpperHalfPlane.upperHalfPlaneSet :=
      hvS.of_le (by simp)
    let E' := complexSurfaceGradientDensity Γ v v₁
    obtain ⟨e⟩ := hAnn i
    have hRay := actual_annular_compact_rayleigh_quarter Γ (U i) (hOpen i) e v hv hvCompact hvU
    change (1 / 4 : ℝ) * (∫ q, ‖v q‖ ^ 2 ∂OrbitSurface.area Γ) ≤ ∫ q, E' q ∂OrbitSurface.area Γ at hRay
    have hM : (∫ q in U i, m q ∂OrbitSurface.area Γ) = ∫ q, ‖v q‖ ^ 2 ∂OrbitSurface.area Γ := by
      calc
        _ = ∫ q in U i, ‖v q‖ ^ 2 ∂OrbitSurface.area Γ := by
          apply setIntegral_congr_fun (hOpen i).measurableSet
          intro q hq
          simp [v, m, hq]
        _ = _ := by
          apply setIntegral_eq_integral_of_ae_compl_eq_zero
          exact Eventually.of_forall fun q hq => by simp [v, hq]
    have hE' : (∫ q in U i, E q ∂OrbitSurface.area Γ) = ∫ q, E' q ∂OrbitSurface.area Γ := by
      calc
        _ = ∫ q in U i, E' q ∂OrbitSurface.area Γ := by
          apply setIntegral_congr_fun (hOpen i).measurableSet
          intro q hq
          obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
          dsimp only [E, E']
          rw [complexSurfaceGradientDensity_projection, complexSurfaceGradientDensity_projection,
            (hNear z hq).fderiv_eq]
        _ = _ := by
          apply setIntegral_eq_integral_of_ae_compl_eq_zero
          exact Eventually.of_forall fun q hq =>
            ActualOperator.complexSurfaceGradientDensity_eq_zero_of_notMem_tsupport Γ v v₁ q
              (fun h => hq (hvU h))
    rwa [hM, hE']
  let O := ⋃ i, U i
  have hmI : Integrable m (OrbitSurface.area Γ) :=
    (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
  have hEZ (q : OrbitSurface Γ) (hq : q ∉ tsupport u) : E q = 0 :=
    ActualOperator.complexSurfaceGradientDensity_eq_zero_of_notMem_tsupport Γ u u₁ q hq
  have hEK : HasCompactSupport E := huK.isCompact.of_isClosed_subset (isClosed_tsupport E)
    (closure_minimal (fun q hq => by_contra fun hn => hq (hEZ q hn)) (isClosed_tsupport u))
  have hEI : Integrable E (OrbitSurface.area Γ) :=
    (continuous_complexSurfaceGradientDensity Γ u u₁).integrable_of_hasCompactSupport hEK
  have hmEq : (∫ q in O, m q ∂OrbitSurface.area Γ) = ∫ q, m q ∂OrbitSurface.area Γ := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact Eventually.of_forall fun q hq => by
      rw [show m q = ‖u q‖ ^ 2 from rfl,
        image_eq_zero_of_notMem_tsupport (fun h => hq (huU h)), norm_zero]
      norm_num
  have hEEq : (∫ q in O, E q ∂OrbitSurface.area Γ) = ∫ q, E q ∂OrbitSurface.area Γ := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact Eventually.of_forall fun q hq => hEZ q (fun h => hq (huU h))
  change (1 / 4 : ℝ) * (∫ q, m q ∂OrbitSurface.area Γ) ≤ ∫ q, E q ∂OrbitSurface.area Γ
  rw [← hmEq, ← hEEq]
  change (1 / 4 : ℝ) * (∫ q in ⋃ i, U i, m q ∂OrbitSurface.area Γ) ≤
    ∫ q in ⋃ i, U i, E q ∂OrbitSurface.area Γ
  rw [integral_iUnion_fintype (fun i => (hOpen i).measurableSet) hDisj (fun _ => hmI.integrableOn),
    integral_iUnion_fintype (fun i => (hOpen i).measurableSet) hDisj (fun _ => hEI.integrableOn),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hLocal i

end WP.V5.Spectral.Classical
