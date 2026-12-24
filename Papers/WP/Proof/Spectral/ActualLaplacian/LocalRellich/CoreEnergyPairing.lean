import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CoreEnergyDensity

/-! The actual graph pairing is exactly the integral of the local gradient density. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set InnerProductSpace
open scoped ContDiff UpperHalfPlane MatrixGroups Topology ComplexConjugate ENNReal

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel WP.V5.Spectral.FilledWeightCocycle

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Any continuous, compactly supported representative of the actual local
gradient density has integral equal to the original graph pairing. -/
theorem compactCore_energy_density_integral_eq_inner
    (p : H Γ × H Γ) {u v : ActualPDE.Surface Γ → ℂ}
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hv : MemLp v 2 (ActualPDE.surfaceArea Γ))
    (huC : HasCompactSupport u)
    (hEq : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = v (OrbitSurface.projection Γ z))
    (huP : hu.2.toLp u = p.1) (hvP : hv.toLp v = p.2)
    {e : ActualPDE.Surface Γ → ℝ} (heC : Continuous e) (heK : HasCompactSupport e)
    (he : ∀ z : ℍ, e (OrbitSurface.projection Γ z) =
      z.im ^ 2 * (‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) 1‖ ^ 2 +
        ‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) Complex.I‖ ^ 2)) :
    (∫ q, e q ∂ActualPDE.surfaceArea Γ) = (⟪p.1, p.2⟫_ℂ).re := by
  let F := ActualPDE.zeroExtendedLift Γ u
  let G : ActualPDE.Surface Γ → ℂ := fun q ↦ (e q : ℂ)
  have hGC : Continuous G := Complex.continuous_ofReal.comp heC
  have hGI : Integrable G (ActualPDE.surfaceArea Γ) :=
    hGC.integrable_of_hasCompactSupport (heK.comp_left Complex.ofReal_zero)
  have hPair : (∫ q, conj (u q) * v q ∂ActualPDE.surfaceArea Γ) = ⟪p.1, p.2⟫_ℂ := by
    rw [← huP, ← hvP, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.2.coeFn_toLp, hv.coeFn_toLp] with q hq₁ hq₂
    simp [hq₁, hq₂, RCLike.inner_apply, mul_comm]
  have hGreen : (∫ q, conj (u q) * v q ∂ActualPDE.surfaceArea Γ) =
      ∫ z in OrbitSurface.fundamentalDomain Γ, hyperbolicGradientPair F F z :=
    quotient_compact_green Γ u u v hu hu huC hv.aestronglyMeasurable hEq
  have hArea : ActualPDE.surfaceArea Γ =
      (volume.restrict (OrbitSurface.fundamentalDomain Γ)).map (OrbitSurface.projection Γ) :=
    OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ)
  have hEG (z : ℍ) : G (OrbitSurface.projection Γ z) = hyperbolicGradientPair F F z := by
    apply Complex.ext
    · exact (he z).trans (hyperbolicGradientPair_self_re F z).symm
    · simp only [G, Complex.ofReal_im, hyperbolicGradientPair, gradientPair, Complex.mul_im,
        Complex.add_im, Complex.ofReal_re, Complex.conj_re, Complex.conj_im]
      ring
  have hIntE : IntegrableOn (fun z ↦ hyperbolicGradientPair F F z)
      (OrbitSurface.fundamentalDomain Γ) volume := by
    rw [hArea] at hGI
    exact (hGI.comp_aemeasurable (OrbitSurface.measurable_projection Γ).aemeasurable).congr
      (ae_of_all _ hEG)
  have hMove : ∫ q, e q ∂ActualPDE.surfaceArea Γ =
      ∫ z in OrbitSurface.fundamentalDomain Γ, e (OrbitSurface.projection Γ z) := by
    rw [hArea, integral_map (OrbitSurface.measurable_projection Γ).aemeasurable
      heC.aestronglyMeasurable]
  rw [hMove, ← hPair, hGreen]
  change _ = Complex.reCLM (∫ z in OrbitSurface.fundamentalDomain Γ, hyperbolicGradientPair F F z)
  rw [← Complex.reCLM.integral_comp_comm hIntE]
  exact integral_congr_ae (ae_of_all _ fun z ↦
    (he z).trans (hyperbolicGradientPair_self_re F z).symm)

/-- Actual compact smooth core pairs admit a continuous, compactly supported
nonnegative gradient density with its exact integral. -/
theorem exists_compactCore_energy_density_eq_inner
    (p : H Γ × H Γ) {u v : ActualPDE.Surface Γ → ℂ}
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hv : MemLp v 2 (ActualPDE.surfaceArea Γ))
    (huC : HasCompactSupport u)
    (hEq : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = v (OrbitSurface.projection Γ z))
    (huP : hu.2.toLp u = p.1) (hvP : hv.toLp v = p.2) :
    ∃ e : ActualPDE.Surface Γ → ℝ, Continuous e ∧ HasCompactSupport e ∧
      (∀ q, 0 ≤ e q) ∧
      (∀ z : ℍ, e (OrbitSurface.projection Γ z) =
        z.im ^ 2 * (‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) 1‖ ^ 2 +
          ‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) Complex.I‖ ^ 2)) ∧
      (∫ q, e q ∂ActualPDE.surfaceArea Γ) = (⟪p.1, p.2⟫_ℂ).re := by
  obtain ⟨e, heC, heK, hePos, he, _⟩ := exists_compactCore_energy_density Γ p hu hv huC hEq huP hvP
  exact ⟨e, heC, heK, hePos, he,
    compactCore_energy_density_integral_eq_inner Γ p hu hv huC hEq huP hvP heC heK he⟩

end WP.V5.Task2.CriticalMoving.ActualOperator
