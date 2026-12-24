import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.UpperHalfPlaneL2Area
import Papers.WP.Proof.Geometry.ActualComplexCollarEnergy.ComplexGradientDensity

/-! The original compact cutoff preserves smoothness and bounds energy by
the actual mass and gradient on its support. -/

noncomputable section
set_option autoImplicit false

open Filter Function MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ContDiff Topology ENNReal

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem zeroExtendedLift_mul (f g : ActualPDE.Surface Γ → ℂ) :
    ActualPDE.zeroExtendedLift Γ (fun q => f q * g q) =
      ActualPDE.zeroExtendedLift Γ f * ActualPDE.zeroExtendedLift Γ g := by
  funext z
  unfold ActualPDE.zeroExtendedLift
  by_cases h : 0 < z.im
  · simp only [Pi.mul_apply, dite_eq_left h]
  · simp only [Pi.mul_apply, dite_eq_right h, mul_zero]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- On the original complement of the support, the native smooth gradient
density vanishes as well. -/
theorem complexSurfaceGradientDensity_eq_zero_of_notMem_tsupport
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (q : ActualPDE.Surface Γ) (hq : q ∉ tsupport u) :
    complexSurfaceGradientDensity Γ u hu q = 0 := by
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
  rw [complexSurfaceGradientDensity_projection]
  let W := OrbitSurface.projection Γ ⁻¹' (tsupport u)ᶜ
  have hW : IsOpen W := (isClosed_tsupport u).isOpen_compl.preimage
    (OrbitSurface.continuous_projection Γ)
  have hImage := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hW
  have hLoc : ActualPDE.zeroExtendedLift Γ u =ᶠ[𝓝 (z : ℂ)] 0 := by
    filter_upwards [hImage.mem_nhds (mem_image_of_mem UpperHalfPlane.coe hq)] with w hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact (dite_eq_left (show 0 < (a : ℂ).im from a.im_pos)).trans
      (image_eq_zero_of_notMem_tsupport ha)
  rw [hLoc.fderiv_eq, fderiv_zero]
  simp

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem cutoff_gradient_pointwise
    (χ u : ActualPDE.Surface Γ → ℂ)
    (hχ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ χ) UpperHalfPlane.upperHalfPlaneSet)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hv : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ (fun q => χ q * u q))
      UpperHalfPlane.upperHalfPlaneSet)
    (q : ActualPDE.Surface Γ) (hχq : ‖χ q‖ ≤ 1) :
    complexSurfaceGradientDensity Γ (fun q => χ q * u q) hv q ≤
      2 * complexSurfaceGradientDensity Γ u hu q +
        2 * ‖u q‖ ^ 2 * complexSurfaceGradientDensity Γ χ hχ q := by
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
  let F := ActualPDE.zeroExtendedLift Γ χ
  let G := ActualPDE.zeroExtendedLift Γ u
  let w : ℂ := z
  have hz : w ∈ UpperHalfPlane.upperHalfPlaneSet := z.im_pos
  have hF : DifferentiableAt ℝ F w := (hχ.differentiableOn (by simp)).differentiableAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hG : DifferentiableAt ℝ G w := (hu.differentiableOn (by simp)).differentiableAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hFz : F w = χ (OrbitSurface.projection Γ z) := dite_eq_left z.im_pos
  have hGz : G w = u (OrbitSurface.projection Γ z) := dite_eq_left z.im_pos
  have hD (a : ℂ) : ‖fderiv ℝ (F * G) w a‖ ^ 2 ≤
      2 * ‖fderiv ℝ G w a‖ ^ 2 + 2 * ‖G w‖ ^ 2 * ‖fderiv ℝ F w a‖ ^ 2 := by
    rw [fderiv_mul hF hG]
    change ‖F w • (fderiv ℝ G w a) + G w • (fderiv ℝ F w a)‖ ^ 2 ≤ _
    have h := norm_add_le (F w • (fderiv ℝ G w a)) (G w • (fderiv ℝ F w a))
    rw [norm_smul, norm_smul] at h
    have hB := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
    have hc : ‖F w‖ ^ 2 ≤ 1 := by
      have hN : ‖F w‖ ≤ (1 : ℝ) := by rwa [hFz]
      exact (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans_eq (by norm_num)
    have hA := mul_le_of_le_one_left (sq_nonneg ‖fderiv ℝ G w a‖) hc
    nlinarith [sq_nonneg (‖F w‖ * ‖fderiv ℝ G w a‖ - ‖G w‖ * ‖fderiv ℝ F w a‖)]
  rw [complexSurfaceGradientDensity_projection, complexSurfaceGradientDensity_projection,
    complexSurfaceGradientDensity_projection, zeroExtendedLift_mul, ← hGz]
  change z.im ^ 2 * (‖fderiv ℝ (F * G) w 1‖ ^ 2 + ‖fderiv ℝ (F * G) w Complex.I‖ ^ 2) ≤
    2 * (z.im ^ 2 * (‖fderiv ℝ G w 1‖ ^ 2 + ‖fderiv ℝ G w Complex.I‖ ^ 2)) +
    2 * ‖G w‖ ^ 2 * (z.im ^ 2 * (‖fderiv ℝ F w 1‖ ^ 2 + ‖fderiv ℝ F w Complex.I‖ ^ 2))
  exact (mul_le_mul_of_nonneg_left (add_le_add (hD 1) (hD Complex.I)) (sq_nonneg _)).trans_eq
    (by ring)

set_option maxHeartbeats 900000 in
-- The integral is supported on the fixed compact cutoff region.
/-- Multiplication by a fixed smooth original cutoff bounds the resulting
global gradient in terms of mass and gradient on its compact support. -/
theorem actual_compact_cutoff_product_energy
    (K : Set (ActualPDE.Surface Γ)) (hK : IsCompact K)
    (χ : ActualPDE.Surface Γ → ℂ) (hχ : Continuous χ)
    (hChi : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ χ) UpperHalfPlane.upperHalfPlaneSet)
    (hχS : tsupport χ ⊆ K) (hχ₁ : ∀ q, ‖χ q‖ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : ActualPDE.Surface Γ → ℂ)
      (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
      (hC1 : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet),
      Integrable (complexSurfaceGradientDensity Γ u hC1) (ActualPDE.surfaceArea Γ) →
      let v (q : ActualPDE.Surface Γ) := χ q * u q
      ∃ hv : ActualPDE.IsSmoothSquareIntegrable Γ v, tsupport v ⊆ K ∧
        let hv₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ v)
            UpperHalfPlane.upperHalfPlaneSet := hv.1.of_le (by simp)
        Integrable (complexSurfaceGradientDensity Γ v hv₁) (ActualPDE.surfaceArea Γ) ∧
          (∫ q, complexSurfaceGradientDensity Γ v hv₁ q ∂ActualPDE.surfaceArea Γ) ≤
            2 * (∫ q in K, complexSurfaceGradientDensity Γ u hC1 q ∂ActualPDE.surfaceArea Γ) +
            2 * B * ∫ q in K, ‖u q‖ ^ 2 ∂ActualPDE.surfaceArea Γ := by
  let hχ₁' : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ χ) UpperHalfPlane.upperHalfPlaneSet :=
    hChi.of_le (by simp)
  let eχ := complexSurfaceGradientDensity Γ χ hχ₁'
  have heχ := continuous_complexSurfaceGradientDensity Γ χ hχ₁'
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn heχ.continuousOn
  let B := max C 0
  refine ⟨B, le_max_right _ _, ?_⟩
  intro u hu hC1 heu v
  have huC : Continuous u := by
    apply (OrbitSurface.continuous_iff Γ u).mpr
    have h := hu.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe (fun z => z.im_pos)
    exact h.congr (fun z => dite_eq_left z.im_pos)
  have hvs : tsupport v ⊆ K := tsupport_mul_subset_left.trans hχS
  have hvC : Continuous v := hχ.mul huC
  have hvK : HasCompactSupport v := hK.of_isClosed_subset (isClosed_tsupport v) hvs
  have hvS : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ v) UpperHalfPlane.upperHalfPlaneSet := by
    rw [show v = fun q => χ q * u q from rfl, zeroExtendedLift_mul]
    exact hChi.mul hu.1
  let hv : ActualPDE.IsSmoothSquareIntegrable Γ v := ⟨hvS, hvC.memLp_of_hasCompactSupport hvK⟩
  let hv₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ v) UpperHalfPlane.upperHalfPlaneSet :=
    hvS.of_le (by simp)
  let ev := complexSurfaceGradientDensity Γ v hv₁
  let eu := complexSurfaceGradientDensity Γ u hC1
  have hevC := continuous_complexSurfaceGradientDensity Γ v hv₁
  have hevZ (q : ActualPDE.Surface Γ) (hq : q ∉ K) : ev q = 0 :=
    complexSurfaceGradientDensity_eq_zero_of_notMem_tsupport Γ v hv₁ q (fun h => hq (hvs h))
  have hevS : HasCompactSupport ev := by
    apply hK.of_isClosed_subset (isClosed_tsupport ev)
    exact closure_minimal (fun q hq => by_contra fun hn => hq (hevZ q hn)) hK.isClosed
  have hevI : Integrable ev (ActualPDE.surfaceArea Γ) :=
    hevC.integrable_of_hasCompactSupport hevS
  refine ⟨hv, hvs, hevI, ?_⟩
  have hZero : (∫ q in Kᶜ, ev q ∂ActualPDE.surfaceArea Γ) = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    exact (ae_restrict_mem (μ := ActualPDE.surfaceArea Γ) hK.isClosed.measurableSet.compl).mono hevZ
  have hPoint (q : ActualPDE.Surface Γ) (hq : q ∈ K) :
      ev q ≤ 2 * eu q + 2 * B * ‖u q‖ ^ 2 := by
    have h := cutoff_gradient_pointwise Γ χ u hχ₁' hC1 hv₁ q (hχ₁ q)
    have hEq : eχ q ≤ B := (le_abs_self _).trans ((hC q hq).trans (le_max_left _ _))
    exact h.trans (add_le_add_right
      ((mul_le_mul_of_nonneg_left hEq (by positivity : 0 ≤ 2 * ‖u q‖ ^ 2)).trans_eq (by ring)) _)
  have huM : Integrable (fun q => ‖u q‖ ^ 2) (ActualPDE.surfaceArea Γ) :=
    (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
  have hInt := setIntegral_mono_on hevI.integrableOn
    (((heu.const_mul 2).add (huM.const_mul (2 * B))).integrableOn)
    hK.isClosed.measurableSet hPoint
  change (∫ q in K, ev q ∂ActualPDE.surfaceArea Γ) ≤
    ∫ q in K, 2 * eu q + 2 * B * ‖u q‖ ^ 2 ∂ActualPDE.surfaceArea Γ at hInt
  rw [integral_add (heu.integrableOn.const_mul 2) (huM.integrableOn.const_mul (2 * B)),
    integral_const_mul, integral_const_mul] at hInt
  exact (integral_add_compl hK.isClosed.measurableSet hevI).symm.trans_le
    (by rw [hZero, add_zero]; exact hInt)

end WP.V5.Task2.CriticalMoving.ActualOperator
