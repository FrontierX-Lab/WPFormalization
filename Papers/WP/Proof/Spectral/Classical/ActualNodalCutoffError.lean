import Papers.WP.Proof.Spectral.Classical.ActualNodalCutoffGradient
import Papers.WP.Proof.Spectral.Classical.PositiveNodalTruncation
import Papers.WP.Proof.Spectral.ActualLaplacian.GlobalEnergy.CompactGradientPair
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CoreEnergyDensity

/-! The weighted cutoff-gradient error vanishes in the original nodal approximation. -/

noncomputable section

open Filter MeasureTheory Set Topology
open scoped UpperHalfPlane MatrixGroups ContDiff

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Task2.CriticalMoving.ActualOperator

attribute [local instance] Classical.propDecidable

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- With the complete-quotient cutoffs, the weighted gradient error of a
positive scalar truncation supported in an open region tends to zero. -/
theorem actual_open_region_cutoff_weighted_energy_tendsto_zero
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (huReal : ∀ p, (u p).im = 0)
    (huEnergy : Integrable (complexSurfaceGradientDensity Γ u (hu.1.of_le (by simp)))
      (ActualPDE.surfaceArea Γ))
    (χ : ℕ → ActualPDE.Surface Γ → ℝ) (C : ℝ)
    (hχ : ∀ n, ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ fun p => (χ n p : ℂ))
      UpperHalfPlane.upperHalfPlaneSet)
    (hχB : ∀ n p, 0 ≤ χ n p ∧ χ n p ≤ 1)
    (hχD : ∀ n (z : ℍ),
      (hyperbolicGradientPair (ActualPDE.zeroExtendedLift Γ fun p => (χ n p : ℂ))
        (ActualPDE.zeroExtendedLift Γ fun p => (χ n p : ℂ)) z).re ≤
          2 * (C / ((n : ℝ) + 1)) ^ 2)
    (D : Set (ActualPDE.Surface Γ)) (hD : IsOpen D) :
    let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    let ψ (n : ℕ) (t : ℝ) : ℝ := Real.smoothTransition ((t - ε n) / ε n)
    let η (n : ℕ) (p : ActualPDE.Surface Γ) : ℂ :=
      if p ∈ D then ((χ n p * ψ n (u p).re : ℝ) : ℂ) else 0
    ∀ (hη : ∀ n, ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ (η n))
          UpperHalfPlane.upperHalfPlaneSet),
      (∀ n, HasCompactSupport (η n) ∧ tsupport (η n) ⊆ D) →
      Tendsto (fun n => ∫ p, complexSurfaceGradientDensity Γ (η n) (hη n) p *
        ‖u p‖ ^ 2 ∂ActualPDE.surfaceArea Γ) atTop (𝓝 0) := by
  intro ε ψ η hη hSupp
  let μ := ActualPDE.surfaceArea Γ
  let hu₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u)
      UpperHalfPlane.upperHalfPlaneSet := hu.1.of_le (by simp)
  let E := complexSurfaceGradientDensity Γ u hu₁
  let w (n : ℕ) := complexSurfaceGradientDensity Γ (η n) (hη n)
  let m (p : ActualPDE.Surface Γ) := ‖u p‖ ^ 2
  let e (n : ℕ) (p : ActualPDE.Surface Γ) := w n p * m p
  let d (n : ℕ) (p : ActualPDE.Surface Γ) := |(u p).re * deriv (ψ n) (u p).re|
  let b (n : ℕ) (p : ActualPDE.Surface Γ) := 2 * (d n p) ^ 2 * E p
  let a (n : ℕ) := 4 * (C / ((n : ℝ) + 1)) ^ 2
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₀ : Tendsto (fun n => 2 * ε n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have hm : Integrable m μ := (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
  have hUCont := actual_complex_surface_continuous Γ u (hu.1.of_le (by simp))
  have hE₀ (p : ActualPDE.Surface Γ) : 0 ≤ E p := by
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
    change 0 ≤ complexSurfaceGradientDensity Γ u hu₁ (OrbitSurface.projection Γ z)
    rw [complexSurfaceGradientDensity_projection Γ u hu₁]
    positivity
  have hw₀ (n : ℕ) (p : ActualPDE.Surface Γ) : 0 ≤ w n p := by
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
    unfold w
    rw [complexSurfaceGradientDensity_projection]
    positivity
  have heI (n : ℕ) : Integrable (e n) μ := by
    have hCont : Continuous (e n) :=
      (continuous_complexSurfaceGradientDensity Γ (η n) (hη n)).mul (hUCont.norm.pow 2)
    have hK : HasCompactSupport (e n) :=
      (actual_gradient_density_hasCompactSupport Γ (η n) (hη n) (hSupp n).1).mul_right
    exact hCont.integrable_of_hasCompactSupport hK
  have hψ (n : ℕ) : ContDiff ℝ 1 (ψ n) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hDerCont (n : ℕ) : Continuous (deriv (ψ n)) := (hψ n).continuous_deriv (by simp)
  have hbCont (n : ℕ) : Continuous (b n) := by
    unfold b d
    have hRe := Complex.continuous_re.comp hUCont
    exact (continuous_const.mul ((hRe.mul ((hDerCont n).comp hRe)).abs.pow 2)).mul
      (continuous_complexSurfaceGradientDensity Γ _ _)
  obtain ⟨B,hB,hDer⟩ := positive_nodal_truncation_weighted_derivative
  have hbD (n : ℕ) (p : ActualPDE.Surface Γ) : ‖b n p‖ ≤ (2 * B ^ 2) * E p := by
    have h := hDer (ε n) (u p).re (hε n)
    change d n p ≤ (if (u p).re ∈ Ioo (ε n) (2 * ε n) then B else 0) at h
    have hd : d n p ≤ B := h.trans (by split_ifs <;> simp [hB])
    have hPos : 0 ≤ b n p :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hE₀ p)
    rw [Real.norm_of_nonneg hPos]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd 2) (by norm_num)) (hE₀ p)
  have hbI (n : ℕ) : Integrable (b n) μ :=
    (huEnergy.const_mul (2 * B ^ 2)).mono' (hbCont n).aestronglyMeasurable
      (ae_of_all _ (hbD n))
  have hbLimit : Tendsto (fun n => ∫ p, b n p ∂μ) atTop (𝓝 0) := by
    have hZero : (∫ _ : ActualPDE.Surface Γ, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
    rw [← hZero]
    apply tendsto_integral_of_dominated_convergence (fun p => (2 * B ^ 2) * E p)
      (fun n => (hbCont n).aestronglyMeasurable) (huEnergy.const_mul _)
      (fun n => ae_of_all _ (hbD n))
    apply ae_of_all
    intro p
    apply tendsto_const_nhds.congr'
    have hOutside : ∀ᶠ n in atTop, (u p).re ∉ Ioo (ε n) (2 * ε n) := by
      by_cases hpos : 0 < (u p).re
      · exact (hε₀.eventually (gt_mem_nhds hpos)).mono fun _ hn h => (lt_asymm hn h.2)
      · exact Eventually.of_forall fun n h => hpos ((hε n).trans h.1)
    filter_upwards [hOutside] with n hn
    have h := hDer (ε n) (u p).re (hε n)
    change d n p ≤ (if (u p).re ∈ Ioo (ε n) (2 * ε n) then B else 0) at h
    rw [ite_eq_right hn] at h
    have hz : d n p = 0 := le_antisymm h (abs_nonneg _)
    simp [b,hz]
  have haLimit : Tendsto (fun n => a n * ∫ p, m p ∂μ) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, one_mul, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
    simpa [a] using ((h.pow 2).const_mul 4).mul_const (∫ p, m p ∂μ)
  have heD (n : ℕ) (p : ActualPDE.Surface Γ) : e n p ≤ a n * m p + b n p := by
    have h := actual_open_region_cutoff_weighted_gradient_le Γ u (hu.1.of_le (by simp)) huReal
      (χ n) (hχ n) (hχB n) (ψ n) (hψ n)
      (fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
      D hD (hη n) (hSupp n).2 p
    have hGrad : complexSurfaceGradientDensity Γ (fun q => (χ n q : ℂ)) (hχ n) p ≤
        2 * (C / ((n : ℝ) + 1)) ^ 2 := by
      obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
      rw [complexSurfaceGradientDensity_projection, ← hyperbolicGradientPair_self_re]
      exact hχD n z
    change e n p ≤ a n * m p + b n p
    calc
      e n p ≤ 2 * m p *
          complexSurfaceGradientDensity Γ (fun q => (χ n q : ℂ)) (hχ n) p + b n p := by
        simpa only [e, m, b, w, d, E, mul_comm (w n p)] using h
      _ ≤ a n * m p + b n p := by
        refine add_le_add ?_ le_rfl
        exact (mul_le_mul_of_nonneg_left hGrad (by dsimp [m]; positivity)).trans_eq
          (by dsimp [a]; ring)
  change Tendsto (fun n => ∫ p, e n p ∂μ) atTop (𝓝 0)
  apply squeeze_zero (fun n => integral_nonneg (fun p => mul_nonneg (hw₀ n p) (sq_nonneg _))) _
    (by simpa only [zero_add] using haLimit.add hbLimit)
  intro n
  rw [← integral_const_mul, ← integral_add (hm.const_mul (a n)) (hbI n)]
  exact integral_mono (heI n) ((hm.const_mul (a n)).add (hbI n)) (heD n)

/-- The actual nodal truncation error vanishes under the complete-quotient
cutoffs, using the shrinking interval in the scalar derivative bound. -/
theorem actual_nodal_cutoff_weighted_energy_tendsto_zero
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (huReal : ∀ p, (u p).im = 0)
    (huEnergy : Integrable (complexSurfaceGradientDensity Γ u (hu.1.of_le (by simp)))
      (ActualPDE.surfaceArea Γ))
    (χ : ℕ → ActualPDE.Surface Γ → ℝ) (C : ℝ)
    (hχ : ∀ n, ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ fun p => (χ n p : ℂ))
      UpperHalfPlane.upperHalfPlaneSet)
    (hχB : ∀ n p, 0 ≤ χ n p ∧ χ n p ≤ 1)
    (hχD : ∀ n (z : ℍ),
      (hyperbolicGradientPair (ActualPDE.zeroExtendedLift Γ fun p => (χ n p : ℂ))
        (ActualPDE.zeroExtendedLift Γ fun p => (χ n p : ℂ)) z).re ≤
          2 * (C / ((n : ℝ) + 1)) ^ 2)
    (x : ActualPDE.Surface Γ) :
    let D := connectedComponentIn {p : ActualPDE.Surface Γ | 0 < (u p).re} x
    let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    let ψ (n : ℕ) (t : ℝ) : ℝ := Real.smoothTransition ((t - ε n) / ε n)
    let η (n : ℕ) (p : ActualPDE.Surface Γ) : ℂ :=
      if p ∈ D then ((χ n p * ψ n (u p).re : ℝ) : ℂ) else 0
    ∀ (hη : ∀ n, ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ (η n))
          UpperHalfPlane.upperHalfPlaneSet),
      (∀ n, HasCompactSupport (η n) ∧ tsupport (η n) ⊆ D) →
      Tendsto (fun n => ∫ p, complexSurfaceGradientDensity Γ (η n) (hη n) p *
        ‖u p‖ ^ 2 ∂ActualPDE.surfaceArea Γ) atTop (𝓝 0) := by
  intro D
  have huCont := actual_complex_surface_continuous Γ u (hu.1.of_le (by simp))
  have hU : IsOpen {q : OrbitSurface Γ | 0 < (u q).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp huCont)
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  exact actual_open_region_cutoff_weighted_energy_tendsto_zero Γ u hu huReal huEnergy χ C hχ hχB hχD D hU.connectedComponentIn

end WP.V5.Spectral.Classical
