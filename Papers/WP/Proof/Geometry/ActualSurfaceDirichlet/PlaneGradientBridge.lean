import Papers.WP.Proof.Geometry.ActualSurfaceDirichlet.ActualQuotientGradient
import Papers.WP.Proof.Geometry.ActualFermiCollarPullback.ActualCollarDirichlet

/-! Literal real/complex coordinate bridge for the same actual gradient energy.
No replacement of the orbit surface, its area, or the original real lift occurs.
-/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

theorem complexGradientDensity_eq_plane (f : (ℝ × ℝ) → ℝ) (z : ℍ)
    (hf : DifferentiableAt ℝ f (z.re, z.im)) :
    complexGradientDensity (f ∘ Complex.equivRealProdCLM) z =
      hyperbolicGradientDensity f z := by
  have h := hf.hasFDerivAt.comp (z : ℂ) Complex.equivRealProdCLM.hasFDerivAt
  have h1 : fderiv ℝ (f ∘ Complex.equivRealProdCLM) (z : ℂ) 1 =
      fderiv ℝ f (z.re, z.im) (1, 0) := by rw [h.fderiv]; rfl
  have hI : fderiv ℝ (f ∘ Complex.equivRealProdCLM) (z : ℂ) Complex.I =
      fderiv ℝ f (z.re, z.im) (0, 1) := by rw [h.fderiv]; rfl
  unfold complexGradientDensity hyperbolicGradientDensity
  rw [h1, hI]

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ))

theorem realComplexLift_eq_plane (u : ActualPDE.Surface Γ → ℝ) :
    realComplexLift Γ u = quotientRealPlaneLift Γ u ∘ Complex.equivRealProdCLM := by
  rfl

theorem quotientRealPlaneLift_eq_complex (u : ActualPDE.Surface Γ → ℝ) :
    quotientRealPlaneLift Γ u = realComplexLift Γ u ∘ Complex.equivRealProdCLM.symm := by
  rfl

theorem actual_plane_lift_contDiffOn (u : ActualPDE.Surface Γ → ℝ)
    (hu : ContDiffOn ℝ 1 (realComplexLift Γ u) UpperHalfPlane.upperHalfPlaneSet) :
    ContDiffOn ℝ 1 (quotientRealPlaneLift Γ u) {p | 0 < p.2} := by
  rw [quotientRealPlaneLift_eq_complex Γ u]
  exact hu.comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn (fun _ hp => hp)

/-- The descended actual density is precisely the previously proved real
Poincare-gradient expression at every actual upstairs point. -/
theorem surfaceGradientDensity_projection_eq_plane (u : ActualPDE.Surface Γ → ℝ)
    (hu : ContDiffOn ℝ 1 (realComplexLift Γ u) UpperHalfPlane.upperHalfPlaneSet) (z : ℍ) :
    surfaceGradientDensity Γ u hu (OrbitSurface.projection Γ z) =
      hyperbolicGradientDensity (quotientRealPlaneLift Γ u) z := by
  rw [surfaceGradientDensity_projection, realComplexLift_eq_plane Γ u]
  apply complexGradientDensity_eq_plane
  exact ((actual_plane_lift_contDiffOn Γ u hu).differentiableOn (by norm_num)).differentiableAt
    ((isOpen_lt continuous_const continuous_snd).mem_nhds z.im_pos)

end WP.V5.Stage1.FermiCollar
