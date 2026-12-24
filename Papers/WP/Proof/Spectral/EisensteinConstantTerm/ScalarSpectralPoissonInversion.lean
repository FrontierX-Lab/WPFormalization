import Papers.WP.Proof.Analysis.CauchyJump.PoissonApproximation
import Mathlib.MeasureTheory.Integral.Prod

/-! Weak recovery of a finite scalar spectral measure from its original
Poisson-regularized density. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Convolution

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.V5.Task2.CriticalMoving.CauchyJump

private theorem poisson_density_uniform_bound {ε : ℝ} (hε : 0<ε) (x : ℝ) :
    ‖poissonDensity ε x‖ ≤ 1/(Real.pi*ε) := by
  rw [Real.norm_of_nonneg (poissonDensity_nonneg hε _),poissonDensity]
  have hδ : 0<Real.pi*(x^2+ε^2) := by positivity
  have hD : 0<Real.pi*ε := by positivity
  apply (div_le_div_iff₀ hδ hD).mpr
  nlinarith only [mul_nonneg Real.pi_pos.le (sq_nonneg x)]

/-- Integrating the original Poisson density against a compact real test
and then removing the positive height recovers its scalar spectral mass. -/
theorem scalar_spectral_measure_poisson_inversion
    (ν : Measure ℝ) [IsFiniteMeasure ν] (φ : ℝ→ℝ) (hφ : UniformContinuous φ)
    (hK : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ x, φ x*(∫ y,poissonDensity ε (x-y) ∂ν))
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x,φ x ∂ν)) := by
  let K := tsupport φ
  have hKC : IsCompact K := hK
  obtain ⟨M,hM⟩ := hKC.exists_bound_of_continuousOn hφ.continuous.continuousOn
  let B := max 0 M
  have hB : 0≤B := le_max_left _ _
  have hBound (x : ℝ) : ‖φ x‖≤B := by
    by_cases hx : x∈K
    · exact (hM x hx).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
      exact hB
  have hFubini (ε : ℝ) (he : 0<ε) :
      (∫ x, φ x*(∫ y,poissonDensity ε (x-y) ∂ν)) =
        ∫ y,poissonConvolution ε φ y ∂ν := by
    let D := (univ : Set ℝ) ×ˢ K
    let f (p : ℝ × ℝ) := φ p.2 * poissonDensity ε (p.2-p.1)
    let m := ν.prod (volume : Measure ℝ)
    have hD : MeasurableSet D := MeasurableSet.univ.prod hKC.isClosed.measurableSet
    have hDfin : m D ≠ ⊤ := by
      dsimp [m,D]
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (measure_ne_top ν univ) hKC.measure_lt_top.ne
    have hDom : Integrable (D.indicator (fun _ : ℝ × ℝ => B*(1/(Real.pi*ε)))) m :=
      (integrableOn_const hDfin).integrable_indicator hD
    have hfC : Continuous f := hφ.continuous.comp continuous_snd |>.mul
      ((poissonDensity_continuous he).comp (continuous_snd.sub continuous_fst))
    have hf : Integrable f m := hDom.mono' hfC.aestronglyMeasurable (ae_of_all _ fun p => by
      by_cases h : p∈D
      · rw [indicator_of_mem h,norm_mul]
        exact mul_le_mul (hBound p.2) (poisson_density_uniform_bound he _) (norm_nonneg _) hB
      · have hp : p.2∉K := fun hK' => h ⟨mem_univ _,hK'⟩
        rw [indicator_of_notMem h,show f p=0 from by simp [f,image_eq_zero_of_notMem_tsupport hp],norm_zero])
    calc
      _ = ∫ x, ∫ y, f (y,x) ∂ν := by simp only [f,integral_const_mul]
      _ = ∫ y, ∫ x, f (y,x) ∂volume ∂ν := integral_integral_swap hf.swap
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          rw [poissonConvolution,convolution_eq_swap]
          simp only [f,ContinuousLinearMap.lsmul_apply,smul_eq_mul]
          apply integral_congr_ae
          exact ae_of_all _ fun x => by
            have h : poissonDensity ε (x-y)=poissonDensity ε (y-x) := by
              unfold poissonDensity
              rw [show x-y = -(y-x) by ring,neg_pow,show (-1:ℝ)^2=1 by norm_num,one_mul]
            change φ x*poissonDensity ε (x-y)=poissonDensity ε (y-x)*φ x
            rw [h,mul_comm]
  have hGoal : Tendsto (fun ε : ℝ => ∫ y,poissonConvolution ε φ y ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y,φ y ∂ν)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let η := δ/(ν.real univ+1)
    have hη : 0<η := div_pos hδ (by positivity)
    filter_upwards [poissonConvolution_uniform_error hφ hB hBound hη,
      (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))] with ε hErr hε
    have hPoint (x : ℝ) : ‖poissonConvolution ε φ x-φ x‖≤η := (hErr x).le
    have hφI : Integrable φ ν := (integrable_const B).mono' hφ.continuous.aestronglyMeasurable
      (ae_of_all _ hBound)
    have hMeas : AEStronglyMeasurable (poissonConvolution ε φ) ν := by
      rw [poissonConvolution]
      exact ((hK.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (poissonDensity_integrable hε).locallyIntegrable hφ.continuous)).aestronglyMeasurable
    have hErrI : Integrable (fun x => poissonConvolution ε φ x-φ x) ν :=
      (integrable_const η).mono' (hMeas.sub hφ.continuous.aestronglyMeasurable) (ae_of_all _ hPoint)
    have hInt : Integrable (poissonConvolution ε φ) ν := by
      apply (hErrI.add hφI).congr
      exact ae_of_all _ fun _ => sub_add_cancel _ _
    rw [dist_eq_norm,←integral_sub hInt hφI]
    have hN := norm_integral_le_of_norm_le_const (ae_of_all ν hPoint)
    refine hN.trans_lt ?_
    unfold η
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0<ν.real univ+1)).mpr
    nlinarith only [hδ]
  apply hGoal.congr'
  filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))] with ε he
  exact (hFubini ε he).symm

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
