import Papers.WP.Proof.Spectral.RegularizedHeatSource.ActualSelbergHeatRealReduction
import Papers.WP.Proof.Spectral.RegularizedHeatSource.GaussianParabolic
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.PoleKernel
import Papers.WP.Proof.Spectral.CriticalScattering.Ratio
import Papers.WP.Proof.External.ActualResidualScattering

/-! Original heat convergence on the full small point window and for the
finite real-pole contributions. The continuous positive phase is exposed
as the exact remaining scattering integrability condition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.RegularizedHeat

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal CriticalScattering
open WP.V5.Stage1.RegularizedVariation

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The entire actual small point-spectral measure, including the constant
and all residual modes, has an absolutely convergent heat transform. -/
theorem actual_subquarter_point_heat_integrable
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (z : ℂ) (hz : 0 ≤ z.re) :
    Integrable (fun lam : ℝ => Complex.exp (-z*(lam : ℂ)))
      ((PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)).restrict (Ico 0 (1/4))) := by
  let ν := PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)
  let I : Set ℝ := Ico 0 (1/4)
  have hCount := Classical.actual_full_small_point_count Γ hG hf
  let : IsFiniteMeasure (ν.restrict I) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hCount.trans_lt (ENNReal.natCast_lt_top _)⟩
  have hC : Continuous (fun lam : ℝ => Complex.exp (-z*(lam : ℂ))) := by fun_prop
  apply (integrable_const (1 : ℝ)).mono' hC.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ico)] with lam hlam
  have hΛ : 0 ≤ lam := hlam.1
  rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz hΛ))

variable (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)

private def gaussianHeat (z : ℂ) (r : ℝ) : ℂ := Complex.exp (-z*((1/4 : ℂ)+(r : ℂ)^2))

private theorem weighted_continuous_nonnegative_integrable_iff (z : ℂ) (f : ℝ → ℝ)
    (hf : Continuous f) (hf₀ : ∀ r, 0 ≤ f r) :
    Integrable (fun r => gaussianHeat z r * (f r : ℂ)) ↔
      Integrable (fun r : ℝ => Real.exp (-z.re*((1/4 : ℝ)+r^2)) * f r) := by
  have hG : Continuous (gaussianHeat z) := by unfold gaussianHeat; fun_prop
  have hMeas : AEStronglyMeasurable (fun r => gaussianHeat z r * (f r : ℂ)) volume :=
    (hG.mul (Complex.continuous_ofReal.comp hf)).aestronglyMeasurable
  rw [← integrable_norm_iff hMeas]
  apply integrable_congr
  apply ae_of_all
  intro r
  change ‖gaussianHeat z r * (f r : ℂ)‖ =
    Real.exp (-z.re*((1/4 : ℝ)+r^2)) * f r
  rw [norm_mul, gaussianHeat, spectral_heat_norm, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (hf₀ r)]

/-- The exact original scattering integrability condition reduces to the
nonnegative analytic phase. All finite real-pole corrections and the
constant term are already integrable against every positive-time Gaussian. -/
theorem actual_scattering_heat_integrable_iff_nonnegative_phase
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ S : ℝ → ℝ, Continuous S ∧ (∀ r, 0 ≤ S r) ∧
      ∀ z : ℂ, 0 < z.re →
        (Integrable (fun r : ℝ => gaussianHeat z r * actualScatteringLogDerivativeDensity Γ C E r) ↔
          Integrable (fun r : ℝ => Real.exp (-z.re*((1/4 : ℝ)+r^2)) * S r)) := by
  obtain ⟨M, s, b, S, hs, _, _, hCont, hPos, hPhase⟩ := Classical.actual_residual_pole_decomposition Γ C E hE hf
  refine ⟨S,hCont,hPos,fun z hz => ?_⟩
  let d (j : Fin M) := s j - 1/2
  have hd (j : Fin M) : 0 < d j := sub_pos.mpr (hs j).1
  let K (r : ℝ) : ℝ := ∑ j : Fin M, 2*d j/((d j)^2+r^2)
  have hKC : Continuous K := by
    unfold K
    apply continuous_finsetSum _
    intro j _
    exact continuous_const.div (by fun_prop) fun r =>
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hd j)) (sq_nonneg r)).ne'
  have hKPos (r : ℝ) : 0 ≤ K r := Finset.sum_nonneg fun j _ => pole_kernel_nonnegative (d j) (hd j) r
  have hK : Integrable (fun r => gaussianHeat z r * (K r : ℂ)) :=
    (weighted_continuous_nonnegative_integrable_iff z K hKC hKPos).mpr
      (finite_heat_weighted_pole_bound M d hd z.re hz.le).1
  let A : ℝ := 2 * Real.log b
  have hA : Integrable (fun r : ℝ => gaussianHeat z r * (A : ℂ)) :=
    (spectral_heat_integrable z hz).mul_const _
  have hRatio (r : ℝ) : actualScatteringLogDerivativeDensity Γ C E r = ((K r - A - S r : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
      have h := hPhase r
      change -(actualScatteringLogDerivativeDensity Γ C E r).re = A + S r - K r at h
      linarith only [h]
    · rw [Complex.ofReal_im]
      exact actual_scattering_ratio_real Γ C E hE hf r
  have hEq (r : ℝ) : gaussianHeat z r * actualScatteringLogDerivativeDensity Γ C E r =
      gaussianHeat z r * (K r : ℂ) - gaussianHeat z r * (A : ℂ) - gaussianHeat z r * (S r : ℂ) := by
    rw [hRatio,Complex.ofReal_sub,Complex.ofReal_sub]
    ring
  rw [← weighted_continuous_nonnegative_integrable_iff z S hCont hPos]
  constructor
  · intro h
    have hh := (hK.sub hA).sub h
    apply hh.congr
    apply ae_of_all
    intro r
    simp only [Pi.sub_apply]
    rw [hEq]
    ring
  · intro h
    exact ((hK.sub hA).sub h).congr (ae_of_all _ fun r => (hEq r).symm)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- With no actual cusps, the scattering term in the original target is
identically zero as an integrand at every complex time. -/
theorem actual_cuspless_scattering_heat_integrable (hC : C.count = 0) (z : ℂ) :
    Integrable (fun r : ℝ => gaussianHeat z r * actualScatteringLogDerivativeDensity Γ C E r) := by
  let : IsEmpty (Fin C.count) := Fin.isEmpty_iff.mpr hC
  have h : scatteringDeterminant Γ C E = fun _ => 1 := funext fun _ => Matrix.det_isEmpty
  simp [actualScatteringLogDerivativeDensity, h]

end WP.V5.Stage1.RegularizedHeat
