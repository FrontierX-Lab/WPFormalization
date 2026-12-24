import Papers.WP.Proof.Geometry.ActualSurfaceDirichlet.SimpleCollarEnergy

/-! The genuine complex gradient on the SAME actual quotient. Its two real
parts are added with coefficient one. The projection formula proves equality
to the complex Fréchet derivative norm, not an arbitrary sum-energy field. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) (u : ActualPDE.Surface Γ → ℂ)

theorem realComplexLift_re_eq :
    realComplexLift Γ (fun x => (u x).re) =
      fun z => (ActualPDE.zeroExtendedLift Γ u z).re := by
  funext z
  unfold realComplexLift ActualPDE.zeroExtendedLift
  split <;> rfl

theorem realComplexLift_im_eq :
    realComplexLift Γ (fun x => (u x).im) =
      fun z => (ActualPDE.zeroExtendedLift Γ u z).im := by
  funext z
  unfold realComplexLift ActualPDE.zeroExtendedLift
  split <;> rfl

theorem actual_complex_lift_re_contDiffOn
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet) :
    ContDiffOn ℝ 1 (realComplexLift Γ (fun x => (u x).re))
      UpperHalfPlane.upperHalfPlaneSet := by
  rw [realComplexLift_re_eq Γ u]
  exact Complex.reCLM.contDiff.comp_contDiffOn hu

theorem actual_complex_lift_im_contDiffOn
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet) :
    ContDiffOn ℝ 1 (realComplexLift Γ (fun x => (u x).im))
      UpperHalfPlane.upperHalfPlaneSet := by
  rw [realComplexLift_im_eq Γ u]
  exact Complex.imCLM.contDiff.comp_contDiffOn hu

def complexSurfaceGradientDensity
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (x : ActualPDE.Surface Γ) : ℝ :=
  surfaceGradientDensity Γ (fun x => (u x).re) (actual_complex_lift_re_contDiffOn Γ u hu) x +
    surfaceGradientDensity Γ (fun x => (u x).im) (actual_complex_lift_im_contDiffOn Γ u hu) x

theorem complexSurfaceGradientDensity_projection
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (z : ℍ) :
    complexSurfaceGradientDensity Γ u hu (OrbitSurface.projection Γ z) =
      z.im ^ 2 * (‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) 1‖ ^ 2 +
        ‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) Complex.I‖ ^ 2) := by
  have hf := (hu.differentiableOn (by norm_num)).differentiableAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have hr := Complex.reCLM.hasFDerivAt.comp (z : ℂ) hf.hasFDerivAt
  have hi := Complex.imCLM.hasFDerivAt.comp (z : ℂ) hf.hasFDerivAt
  change HasFDerivAt (fun w => (ActualPDE.zeroExtendedLift Γ u w).re) _ _ at hr
  change HasFDerivAt (fun w => (ActualPDE.zeroExtendedLift Γ u w).im) _ _ at hi
  unfold complexSurfaceGradientDensity
  rw [surfaceGradientDensity_projection, surfaceGradientDensity_projection,
    realComplexLift_re_eq, realComplexLift_im_eq]
  unfold complexGradientDensity
  rw [hr.fderiv, hi.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.sq_norm, Complex.normSq_apply]
  ring

theorem continuous_complexSurfaceGradientDensity
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet) :
    Continuous (complexSurfaceGradientDensity Γ u hu) :=
  (continuous_surfaceGradientDensity Γ _ (actual_complex_lift_re_contDiffOn Γ u hu)).add
    (continuous_surfaceGradientDensity Γ _ (actual_complex_lift_im_contDiffOn Γ u hu))

end WP.V5.Stage1.FermiCollar
