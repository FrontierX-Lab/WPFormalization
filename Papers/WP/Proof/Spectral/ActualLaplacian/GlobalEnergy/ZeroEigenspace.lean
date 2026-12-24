import Papers.WP.Proof.Spectral.ActualLaplacian.GlobalEnergy.SmoothGraphEnergy
import Papers.WP.Proof.Spectral.OriginalRayleigh.Constant

/-! The zero eigenspace of the original quotient Laplacian consists of
constant functions, by the actual gradient inequality for a smooth graph pair. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ContDiff Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem actual_smooth_constant_of_zero_surface_gradient
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hC1 : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hI : Integrable (complexSurfaceGradientDensity Γ u hC1) (ActualPDE.surfaceArea Γ))
    (hZ : (∫ q, complexSurfaceGradientDensity Γ u hC1 q ∂ActualPDE.surfaceArea Γ) ≤ 0) :
    ∀ q, u q = u (OrbitSurface.projection Γ UpperHalfPlane.I) := by
  let e := complexSurfaceGradientDensity Γ u hC1
  have hC : Continuous e := continuous_complexSurfaceGradientDensity Γ u hC1
  have he₀ (q : ActualPDE.Surface Γ) : 0 ≤ e q := by
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
    change 0 ≤ complexSurfaceGradientDensity Γ u hC1 (OrbitSurface.projection Γ z)
    rw [complexSurfaceGradientDensity_projection]
    positivity
  have hZ' : (∫ q, e q ∂ActualPDE.surfaceArea Γ) = 0 :=
    le_antisymm hZ (integral_nonneg he₀)
  have he : e = 0 :=
    Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg he₀ hI).mp hZ') hC continuous_const
  let F := ActualPDE.zeroExtendedLift Γ u
  have hD (z : ℍ) : fderiv ℝ F (z : ℂ) = 0 := by
    have hz : z.im ^ 2 * (‖fderiv ℝ F (z : ℂ) 1‖ ^ 2 + ‖fderiv ℝ F (z : ℂ) Complex.I‖ ^ 2) = 0 := by
      rw [← complexSurfaceGradientDensity_projection Γ u hC1 z]
      exact congrFun he (OrbitSurface.projection Γ z)
    have hSum := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 z.im_ne_zero)
    have hOne : fderiv ℝ F (z : ℂ) 1 = 0 := by
      apply norm_eq_zero.mp
      nlinarith [sq_nonneg ‖fderiv ℝ F (z : ℂ) Complex.I‖]
    have hI' : fderiv ℝ F (z : ℂ) Complex.I = 0 := by
      apply norm_eq_zero.mp
      nlinarith [sq_nonneg ‖fderiv ℝ F (z : ℂ) 1‖]
    ext w
    have hComp : w.re • (1 : ℂ) + w.im • Complex.I = w := by apply Complex.ext <;> simp
    calc
      (fderiv ℝ F (z : ℂ)) w =
          (fderiv ℝ F (z : ℂ)) (w.re • (1 : ℂ) + w.im • Complex.I) := by rw [hComp]
      _ = 0 := by simp only [map_add, map_smul, hOne, hI', smul_zero, add_zero]
      _ = _ := rfl
  intro q
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
  have hconv : Convex ℝ UpperHalfPlane.upperHalfPlaneSet := convex_halfSpace_im_gt 0
  have hi := hconv.is_const_of_fderivWithin_eq_zero (hu.1.differentiableOn (by simp))
    (fun w hw => by
      rw [fderivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hw, hD ⟨w, hw⟩])
    (show (z : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet from z.im_pos)
    (show (UpperHalfPlane.I : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet from UpperHalfPlane.I.im_pos)
  simpa only [ActualPDE.zeroExtendedLift, dite_eq_left (show 0 < (z : ℂ).im from z.im_pos),
    dite_eq_left (show 0 < (UpperHalfPlane.I : ℂ).im from UpperHalfPlane.I.im_pos)] using hi

variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- The direct zero-eigenspace argument uses the actual graph Green estimate
and the original full-support area. -/
theorem zero_eigenspace_eq_constants_from_graph_energy
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) :
    eigenspace (laplacian Γ hG) 0 = constants Γ := by
  let A := laplacian Γ hG
  have hOne : oneL2 Γ ∈ eigenspace A 0 :=
    WP.V5.Spectral.OriginalRayleigh.source_oneL2_mem_eigenspace_zero Γ hG
  apply le_antisymm
  · intro f hf
    have hPDE : f ∈ ActualPDE.eigenL2Vectors Γ 0 :=
      (eigenspace_carrier_eq_pde Γ hG 0) ▸ hf
    obtain ⟨u, hu, hLp⟩ := hPDE
    have hP (z : ℍ) : ActualPDE.positiveHyperbolicExpression Γ u z =
        (0 : ActualPDE.Surface Γ → ℂ) (OrbitSurface.projection Γ z) := by simpa using hu.2 z
    have hG' := actual_smooth_graph_gradient_energy_le Γ u 0 hu.1 MemLp.zero hP
    have hZ : (∫ q, complexSurfaceGradientDensity Γ u (hu.1.1.of_le (by simp)) q
        ∂ActualPDE.surfaceArea Γ) ≤ 0 := by
      simpa only [MemLp.toLp_zero, inner_zero_right, Complex.zero_re] using hG'.2
    let c := u (OrbitSurface.projection Γ UpperHalfPlane.I)
    have hconst := actual_smooth_constant_of_zero_surface_gradient Γ u hu.1 _ hG'.1 hZ
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c, ?_⟩
    rw [← hLp]
    let f₁ : ActualPDE.Surface Γ → ℂ := fun _ => 1
    have h₁ : MemLp f₁ 2 (ActualPDE.surfaceArea Γ) := memLp_const _
    change c • h₁.toLp f₁ = hu.1.2.toLp u
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact Eventually.of_forall fun p => by simpa [f₁] using (hconst p).symm
  · intro f hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
    exact Submodule.smul_mem _ a hOne

end WP.V5.Task2.CriticalMoving.ActualOperator
