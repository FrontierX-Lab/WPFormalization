import Papers.WP.Proof.Geometry.ActualWeakGradient.ActualC1FormEnergy
import Papers.WP.Proof.Geometry.ActualSurfaceDirichlet.PlaneGradientBridge
import Mathlib.Analysis.Complex.Convex

/-! Vanishing physical Dirichlet energy of a smooth quotient function
forces the function to be constant. The argument uses the same quotient
area and the descended real gradient densities. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem real_const_of_zero_gradientEnergy
    (v : ActualPDE.Surface Γ → ℝ)
    (hv : ContDiffOn ℝ 1 (realComplexLift Γ v) UpperHalfPlane.upperHalfPlaneSet)
    (hzero : (∫⁻ z : ℍ in OrbitSurface.fundamentalDomain Γ,
      ENNReal.ofReal (complexGradientDensity (realComplexLift Γ v) z)) = 0) :
    ∀ p : ActualPDE.Surface Γ, v p = v (OrbitSurface.projection Γ UpperHalfPlane.I) := by
  let density := surfaceGradientDensity Γ v hv
  have hcont : Continuous density := continuous_surfaceGradientDensity Γ v hv
  have hnonneg (p : ActualPDE.Surface Γ) : 0 ≤ density p := by
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ p
    rw [show density (OrbitSurface.projection Γ z) =
      complexGradientDensity (realComplexLift Γ v) z from rfl]
    unfold complexGradientDensity
    positivity
  have henergy : (∫⁻ p, ENNReal.ofReal (density p) ∂ActualPDE.surfaceArea Γ) = 0 := by
    change (∫⁻ p, ENNReal.ofReal (density p) ∂OrbitSurface.area Γ) = 0
    rw [OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ),
      lintegral_map hcont.measurable.ennreal_ofReal (OrbitSurface.measurable_projection Γ)]
    exact hzero
  have hae := (lintegral_eq_zero_iff hcont.measurable.ennreal_ofReal).mp henergy
  have hreal : density =ᵐ[ActualPDE.surfaceArea Γ] 0 := by
    filter_upwards [hae] with p hp
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hp) (hnonneg p)
  have heq : density = 0 := Measure.eq_of_ae_eq hreal hcont continuous_const
  let F := realComplexLift Γ v
  have hdiff := hv.differentiableOn (by norm_num)
  have hd (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) : fderiv ℝ F z = 0 := by
    let w : ℍ := ⟨z, hz⟩
    have hzero' : w.im ^ 2 * ((fderiv ℝ F z 1) ^ 2 +
        (fderiv ℝ F z Complex.I) ^ 2) = 0 := by
      change density (OrbitSurface.projection Γ w) = 0
      rw [heq]
      rfl
    have hsum := (mul_eq_zero.mp hzero').resolve_left (pow_ne_zero 2 w.im_ne_zero)
    have h1 : fderiv ℝ F z 1 = 0 := by nlinarith [sq_nonneg (fderiv ℝ F z Complex.I)]
    have hI : fderiv ℝ F z Complex.I = 0 := by nlinarith [sq_nonneg (fderiv ℝ F z 1)]
    ext t
    have ht : t.re • (1 : ℂ) + t.im • Complex.I = t := by
      apply Complex.ext <;> simp
    calc
      fderiv ℝ F z t = fderiv ℝ F z (t.re • (1 : ℂ) + t.im • Complex.I) := by rw [ht]
      _ = 0 := by simp only [map_add, map_smul, h1, hI, smul_zero, add_zero]
      _ = _ := rfl
  intro p
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ p
  have hconv : Convex ℝ UpperHalfPlane.upperHalfPlaneSet := convex_halfSpace_im_gt 0
  have he := hconv.is_const_of_fderivWithin_eq_zero hdiff
    (fun q hq => by rw [fderivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hq, hd q hq])
    (show (z : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet from z.im_pos)
    (show (UpperHalfPlane.I : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet from UpperHalfPlane.I.im_pos)
  simpa only [F, realComplexLift_projection] using he

/-- The physical gradient of a smooth complex-valued quotient function
sees both real coordinates. Its exact zero energy forces a constant. -/
theorem actual_smooth_const_of_gradientEnergy_eq_zero
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hzero : gradientEnergy Γ (fun p => fderiv ℝ (planeLift Γ u) p (1, 0))
      (fun p => fderiv ℝ (planeLift Γ u) p (0, 1)) = 0) :
    ∀ p : ActualPDE.Surface Γ, u p = u (OrbitSurface.projection Γ UpperHalfPlane.I) := by
  have hpart (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
      ∀ p, L (u p) = L (u (OrbitSurface.projection Γ UpperHalfPlane.I)) := by
    let v := fun p => L (u p)
    have heq : realComplexLift Γ v = L ∘ ActualPDE.zeroExtendedLift Γ u := by
      funext z
      unfold realComplexLift ActualPDE.zeroExtendedLift
      by_cases hz : 0 < z.im <;> simp [hz, v]
    have hv : ContDiffOn ℝ 1 (realComplexLift Γ v) UpperHalfPlane.upperHalfPlaneSet := by
      rw [heq]
      exact L.contDiff.contDiffOn.comp (hu.1.of_le (by simp)) (mapsTo_univ _ _)
    apply real_const_of_zero_gradientEnergy Γ v hv
    refine le_antisymm (le_trans (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_) hzero.le) bot_le
    rw [← surfaceGradientDensity_projection Γ v hv z,
      surfaceGradientDensity_projection_eq_plane Γ v hv z]
    have hplane : quotientRealPlaneLift Γ v = L ∘ planeLift Γ u := by
      funext p
      unfold quotientRealPlaneLift planeLift ActualPDE.zeroExtendedLift
      by_cases hp : 0 < p.2 <;> simp [hp, v]
    have hf : DifferentiableAt ℝ (planeLift Γ u) (z.re, z.im) :=
      ((actual_smooth_plane_C1 Γ u hu).differentiableOn (by norm_num)).differentiableAt
        ((isOpen_lt continuous_const continuous_snd).mem_nhds z.im_pos)
    have hfL := L.hasFDerivAt.comp (z.re, z.im) hf.hasFDerivAt
    rw [hyperbolicGradientDensity, hplane, hfL.fderiv]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    let dx := fderiv ℝ (planeLift Γ u) (z.re, z.im) (1, 0)
    let dy := fderiv ℝ (planeLift Γ u) (z.re, z.im) (0, 1)
    change (L dx) ^ 2 + (L dy) ^ 2 ≤ ‖dx‖ ^ 2 + ‖dy‖ ^ 2
    have hSq (z : ℂ) : (L z) ^ 2 ≤ ‖z‖ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg z)]; exact hL z)
    exact add_le_add (hSq dx) (hSq dy)
  intro p
  exact Complex.ext (hpart Complex.reCLM Complex.abs_re_le_norm p)
    (hpart Complex.imCLM Complex.abs_im_le_norm p)

end WP.V5.Stage1.FermiCollar
