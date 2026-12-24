import Papers.WP.Proof.Volumes.FirstCorrection.ZeroKernelJets
import Papers.WP.Proof.Analysis.WeightMomentComplexification

/-! Exact first three moments of the actual kernel weights at parameter zero.
The shifted first-root deflation and its true Taylor inverse supply the jets. -/
noncomputable section
namespace WP.Analysis
open PowerSeries

lemma zero_deflated_shift_coefficient (n : ℕ) :
    WP.coeff (fun v : ℂ => deflatedBarK 0 (1+v)) n =
      -iteratedDeriv (n+1) (barK 0) 1 / ((n+1).factorial : ℂ) := by
  rw [deflatedBarK_shift_coeff 0 ⟨le_rfl, y₀_pos.le⟩, WP.coeff,
    iteratedDeriv_comp_const_add]
  simp only [add_zero, neg_div]

lemma zero_weight_shift_taylor :
    taylor (fun v : ℂ => weightGenerating 0 (1+v)) =
      (taylor (fun v : ℂ => deflatedBarK 0 (1+v)))⁻¹ := by
  have hA : AnalyticAt ℂ (fun v : ℂ => deflatedBarK 0 (1+v)) 0 := by
    have hi : AnalyticAt ℂ (fun v : ℂ => 1+v) 0 := analyticAt_const.add analyticAt_id
    simpa only [Function.comp_def] using
      ((deflatedBarK_differentiable 0).analyticAt (1+(0 : ℂ))).comp hi
  have hzero : deflatedBarK 0 (1+(0 : ℂ)) ≠ 0 := by
    rw [add_zero, deflatedBarK_one, ← iteratedDeriv_one, barK_zero_jet_one]
    norm_num
  exact taylor_inv hA hzero

private lemma zero_deflated_coeff_0 :
    deflatedBarK 0 1 = (1/2 : ℂ) := by
  rw [deflatedBarK_one, ← iteratedDeriv_one, barK_zero_jet_one]
  norm_num

private lemma zero_deflated_coeff_1 :
    WP.coeff (fun v : ℂ => deflatedBarK 0 (1+v)) 1 = -(3/8 : ℂ) := by
  rw [zero_deflated_shift_coefficient]
  norm_num [barK_zero_jet_two]

private lemma zero_deflated_coeff_2 :
    WP.coeff (fun v : ℂ => deflatedBarK 0 (1+v)) 2 =
      (15-(Real.pi : ℂ)^2)/48 := by
  rw [zero_deflated_shift_coefficient]
  norm_num [barK_zero_jet_three]
  ring

private lemma zero_deflated_coeff_3 :
    WP.coeff (fun v : ℂ => deflatedBarK 0 (1+v)) 3 =
      (10*(Real.pi : ℂ)^2-105)/384 := by
  rw [zero_deflated_shift_coefficient]
  norm_num [barK_zero_jet_four]
  ring

lemma zero_weight_shift_coefficient_zero :
    WP.coeff (fun v : ℂ => weightGenerating 0 (1+v)) 0 = 2 := by
  rw [← taylor_coeff, zero_weight_shift_taylor, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_inv]
  norm_num [zero_deflated_coeff_0]

lemma zero_weight_shift_coefficient_one :
    WP.coeff (fun v : ℂ => weightGenerating 0 (1+v)) 1 = (3/2 : ℂ) := by
  rw [← taylor_coeff, zero_weight_shift_taylor, PowerSeries.coeff_inv]
  have h : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1), (1,0)} := rfl
  rw [h]
  norm_num [coeff_zero_eq_constantCoeff, zero_deflated_coeff_0, zero_deflated_coeff_1]

lemma zero_weight_shift_coefficient_two :
    WP.coeff (fun v : ℂ => weightGenerating 0 (1+v)) 2 = -(1/8 : ℂ)+(Real.pi : ℂ)^2/12 := by
  have h1 : PowerSeries.coeff 1 ((taylor (fun v : ℂ => deflatedBarK 0 (1+v)))⁻¹) = (3/2 : ℂ) := by
    rw [← zero_weight_shift_taylor, taylor_coeff, zero_weight_shift_coefficient_one]
  rw [← taylor_coeff, zero_weight_shift_taylor, PowerSeries.coeff_inv]
  have h : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0,2), (1,1), (2,0)} := rfl
  rw [h]
  norm_num [coeff_zero_eq_constantCoeff, zero_deflated_coeff_0, zero_deflated_coeff_1,
    zero_deflated_coeff_2, h1]
  ring

lemma zero_weight_shift_coefficient_three :
    WP.coeff (fun v : ℂ => weightGenerating 0 (1+v)) 3 = (1/16 : ℂ)+(Real.pi : ℂ)^2/48 := by
  have h1 : PowerSeries.coeff 1 ((taylor (fun v : ℂ => deflatedBarK 0 (1+v)))⁻¹) = (3/2 : ℂ) := by
    rw [← zero_weight_shift_taylor, taylor_coeff, zero_weight_shift_coefficient_one]
  have h2 : PowerSeries.coeff 2 ((taylor (fun v : ℂ => deflatedBarK 0 (1+v)))⁻¹) =
      -(1/8 : ℂ)+(Real.pi : ℂ)^2/12 := by
    rw [← zero_weight_shift_taylor, taylor_coeff, zero_weight_shift_coefficient_two]
  rw [← taylor_coeff, zero_weight_shift_taylor, PowerSeries.coeff_inv]
  have h : Finset.HasAntidiagonal.antidiagonal (3 : ℕ) = {(0,3), (1,2), (2,1), (3,0)} := rfl
  rw [h]
  norm_num [coeff_zero_eq_constantCoeff, zero_deflated_coeff_0, zero_deflated_coeff_1,
    zero_deflated_coeff_2, zero_deflated_coeff_3, h1, h2]
  ring

lemma zero_weight_jet_coefficient (n : ℕ) :
    iteratedDeriv n (weightGenerating 0) 1 = (n.factorial : ℂ)*
      WP.coeff (fun v : ℂ => weightGenerating 0 (1+v)) n := by
  simp only [WP.coeff, iteratedDeriv_comp_const_add, add_zero]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

lemma zero_weight_jet_one : iteratedDeriv 1 (weightGenerating 0) 1 = (3/2 : ℂ) := by
  rw [zero_weight_jet_coefficient, zero_weight_shift_coefficient_one]
  norm_num

lemma zero_weight_jet_two :
    iteratedDeriv 2 (weightGenerating 0) 1 = -(1/4 : ℂ)+(Real.pi : ℂ)^2/6 := by
  rw [zero_weight_jet_coefficient, zero_weight_shift_coefficient_two]
  norm_num
  ring

lemma zero_weight_jet_three :
    iteratedDeriv 3 (weightGenerating 0) 1 = (3/8 : ℂ)+(Real.pi : ℂ)^2/8 := by
  rw [zero_weight_jet_coefficient, zero_weight_shift_coefficient_three]
  norm_num
  ring

lemma moment_one_zero_parameter : moment₁ 0 = (3/2 : ℝ) := by
  change (∑' n : ℕ, (n : ℝ)*weight 0 n) = _
  rw [first_weight_moment_kernel_deriv 0 ⟨le_rfl, y₀_pos.le⟩,
    ← iteratedDeriv_one, barK_zero_jet_one, barK_zero_jet_two]
  norm_num

end WP.Analysis

namespace WP.HigherOrder
open WP.Analysis

lemma kernelMoment_two_zero : kernelMoment 2 0 = 5/4+Real.pi^2/6 := by
  rw [weight_moment_eq_stirling_jets 2 0 ⟨le_rfl, y₀_pos.le⟩]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond_succ_succ,
    zero_weight_jet_one, zero_weight_jet_two, ← Complex.ofReal_pow]
  ring

lemma kernelMoment_three_zero : kernelMoment 3 0 = 9/8+5*Real.pi^2/8 := by
  rw [weight_moment_eq_stirling_jets 3 0 ⟨le_rfl, y₀_pos.le⟩]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond_succ_succ,
    zero_weight_jet_one, zero_weight_jet_two, zero_weight_jet_three, ← Complex.ofReal_pow]
  ring

end WP.HigherOrder
