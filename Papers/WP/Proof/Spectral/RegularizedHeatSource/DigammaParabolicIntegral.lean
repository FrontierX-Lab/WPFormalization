import Papers.WP.Proof.Spectral.RegularizedHeatSource.DigammaLaplaceTerms
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The literal real digamma in the parabolic term is the Bose-weighted
cosine difference, with the exact Euler constant. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace WP.V5.Stage1.RegularizedHeat

/-- The actual positive parabolic Laplace terms sum to the literal
digamma kernel at every positive height. -/
theorem digamma_laplace_series_at_positive_time (r t : ℝ) (ht : 0<t) :
    HasSum (fun n : ℕ => Real.exp (-((n:ℝ)+1)*t)*(1-Real.cos (r*t)))
      ((1-Real.cos (r*t))/(Real.exp t-1)) := by
  let a := Real.exp (-t)
  have ha : 0<a := Real.exp_pos _
  have ha₁ : a<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have h := ((hasSum_geometric_of_lt_one ha.le ha₁).mul_left a).mul_right (1-Real.cos (r*t))
  convert h using 1
  · ext n
    congr 1
    change Real.exp (-((n:ℝ)+1)*t)=a*a^n
    rw [←pow_succ',show -((n:ℝ)+1)*t=((n+1:ℕ):ℝ)*(-t) by push_cast; ring,
      Real.exp_nat_mul]
  · have hE : Real.exp t≠0 := (Real.exp_pos _).ne'
    have hE₁ : Real.exp t-1≠0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
    dsimp only [a]
    rw [Real.exp_neg]
    have hA : 1-(Real.exp t)⁻¹≠0 := by
      simpa only [a,Real.exp_neg] using (sub_pos.mpr ha₁).ne'
    field_simp [hE,hE₁,hA]

/-- The real Gamma logarithmic derivative appearing in the original
trace formula, after adding Euler's constant, is the exact integral of
the positive normalized cosine difference. -/
theorem original_digamma_parabolic_integral (r : ℝ) :
    IntegrableOn (fun t : ℝ => (1-Real.cos (r*t))/(Real.exp t-1)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), (1-Real.cos (r*t))/(Real.exp t-1)) =
      (Complex.digamma (1+Complex.I*(r:ℂ))).re+Real.eulerMascheroniConstant := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (n : ℕ) (t : ℝ) := Real.exp (-((n:ℝ)+1)*t)*(1-Real.cos (r*t))
  have hF (n : ℕ) : Integrable (F n) μ :=
    (real_digamma_reciprocal_difference_integral r ((n:ℝ)+1) (by positivity)).1
  have hNon (n : ℕ) (t : ℝ) : 0≤F n t :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one _))
  have hVal (n : ℕ) : (∫ t,F n t ∂μ) =
      ((n:ℝ)+1)⁻¹-(((((n:ℝ)+1:ℝ):ℂ)+Complex.I*(r:ℂ))⁻¹).re :=
    (real_digamma_reciprocal_difference_integral r ((n:ℝ)+1) (by positivity)).2
  have hSum : HasSum (fun n => ∫ t,F n t ∂μ)
      ((Complex.digamma (1+Complex.I*(r:ℂ))).re+Real.eulerMascheroniConstant) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => integral_nonneg (hNon n))]
    rw [←map_add_atTop_eq_nat 1, tendsto_map'_iff]
    change Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n+1), ∫ t,F i t ∂μ) atTop _
    simp_rw [hVal]
    exact tendsto_real_digamma_positive_reciprocal_differences r
  have hSumNorm : Summable (fun n => ∫ t,‖F n t‖ ∂μ) := by
    simpa only [Real.norm_of_nonneg (hNon _ _)] using hSum.summable
  have hRow : (fun t : ℝ => ∑' n,F n t) =ᵐ[μ]
      fun t => (1-Real.cos (r*t))/(Real.exp t-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (digamma_laplace_series_at_positive_time r t ht).tsum_eq
  have hG (t : ℝ) : 0≤ ∑' n,F n t := tsum_nonneg fun n => hNon n t
  have hGInt : Integrable (fun t => ∑' n,F n t) μ := by
    refine ⟨(AEMeasurable.tsum fun n => (hF n).aemeasurable).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hSumPoint : (fun t : ℝ => ENNReal.ofReal ‖∑' n,F n t‖) =ᵐ[μ]
        (fun t : ℝ => ∑' n, ENNReal.ofReal (F n t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change ENNReal.ofReal ‖∑' n,F n t‖ = _
      rw [Real.norm_of_nonneg (hG t)]
      exact ENNReal.ofReal_tsum_of_nonneg (fun n => hNon n t)
        (digamma_laplace_series_at_positive_time r t ht).summable
    rw [lintegral_congr_ae hSumPoint]
    rw [lintegral_tsum (fun n => (hF n).aemeasurable.ennreal_ofReal)]
    have hRead (n : ℕ) : (∫⁻ t, ENNReal.ofReal (F n t) ∂μ) =
        ENNReal.ofReal (∫ t,F n t ∂μ) := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hNon n)) (hF n).aestronglyMeasurable,
        ENNReal.ofReal_toReal]
      simpa only [Real.norm_of_nonneg (hNon n _)] using ((hasFiniteIntegral_iff_norm (F n)).mp (hF n).hasFiniteIntegral).ne
    simp only [hRead]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hNon n)) hSum.summable]
    exact ENNReal.ofReal_lt_top
  refine ⟨hGInt.congr hRow,?_⟩
  calc
    _ = ∫ t,∑' n,F n t ∂μ := integral_congr_ae hRow.symm
    _ = ∑' n,∫ t,F n t ∂μ := (integral_tsum_of_summable_integral_norm hF hSumNorm).symm
    _ = _ := hSum.tsum_eq

end WP.V5.Stage1.RegularizedHeat
