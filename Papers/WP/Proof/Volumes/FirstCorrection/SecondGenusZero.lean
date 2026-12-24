import Papers.WP.Proof.HigherOrder.SecondCoefficientCoherence
import Papers.WP.Proof.HigherOrder.HierarchyIdentities
import Papers.WP.Proof.Volumes.OriginNormalization
import Papers.WP.Proof.Volumes.FirstCorrection.CubicEvaluation
import Papers.WP.Proof.Volumes.FirstCorrection.ZeroKernelJets
import Papers.WP.Proof.Volumes.FirstCorrection.ZeroKernelCoefficients
import Papers.WP.Proof.Volumes.FirstCorrection.ZeroKernelWeightMoments
import Papers.WP.Proof.Volumes.FirstCorrection.ZeroKernelMoments

noncomputable section
namespace WP.HigherOrder
open PowerSeries

/-- At two markings the only separating term of order two is the
twice-marked torus. This identity concerns the actual canonical series. -/
lemma genusCoefficient_two_two (P : PsiTheory) (Y : ℝ)
    (hY : Y ∈ Set.Icc (0 : ℝ) y₀) :
    genusCoefficient P Y 2 2 = secondProfile Y [1, 0] -
      3 * smallW P Y 1 [0, 0] * (A Y)^2 := by
  have hk := formalGenus_kdv_coefficient P Y 2 (by omega) 2
  rw [formalGenus, PowerSeries.coeff_mk] at hk
  rw [hk]
  simp only [genusSeries, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub, List.replicate_succ, List.replicate_zero]
  norm_num only [Stable, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceLeDiff, and_self, and_true, and_false, ite_true, ite_false,
    Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, add_zero]
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  rw [ratioSeries_coeff_loss Y _ (formalCusp_constant P Y)
    (formalGenus_constant P Y) 2 1 0]
  rw [show PowerSeries.coeff 2 (formalProfile P Y [1, 0]) =
      profileCoefficient P Y [1, 0] 2 by simp only [formalProfile, PowerSeries.coeff_mk],
    profileCoefficient_two P Y hY]
  ring

lemma smallW_torus_two (P : PsiTheory) (Y : ℝ)
    (hY : Y ∈ Set.Icc (0 : ℝ) y₀) :
    smallW P Y 1 [0, 0] = ((theta Y 1)^2 + 5 * theta Y 2) / 2 := by
  obtain ⟨h03, h11, h10⟩ := initial_amplitudes P Y hY
  have h01 : normalized P 0 [0] Y = 0 :=
    normalized_unstable P 0 [0] Y (by norm_num [Stable])
  have h02 : normalized P 0 [0, 0] Y = 0 :=
    normalized_unstable P 0 [0, 0] Y (by norm_num [Stable])
  have hc0 : normalizedChildren P 1 0 [0] Y = 0 := by
    norm_num [normalizedChildren, Finset.sum_range_succ]
  have hc1 : normalizedChildren P 1 1 [0] Y = theta Y 1 / 8 := by
    norm_num [normalizedChildren, Finset.sum_range_succ, h10]
  have hc2 : normalizedChildren P 1 2 [0] Y = 5 / 8 := by
    norm_num [normalizedChildren, Finset.sum_range_succ, selected,
      Finset.powerset_insert, h01, h02, h03, h11]
    have hp : ({0} : Finset ℕ).powerset = {∅, {0}} := by decide
    rw [hp]
    simp [h01, h02]
  have he := normalized_positive_convolution P 1 0 [0] Y
    (by norm_num [complexity]) (by norm_num [dimension]) hY
  norm_num only [deficit, dimension, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
    Finset.sum_range_succ, Finset.sum_range_zero, List.map_cons, List.map_nil,
    Int.ofNat_eq_natCast, Nat.cast_zero, Nat.zero_add, hc0, hc1, hc2,
    mul_zero, zero_add] at he
  rw [smallW, he]
  norm_num
  ring

set_option maxHeartbeats 2400000 in
lemma transportGamma_two_three_zero_of_kernel_values
    (hA : A 0 = 1 / Real.pi^2) (hT : Theta 0 = 2)
    (hM1 : moment₁ 0 = 3/2)
    (hM2 : kernelMoment 2 0 = 5/4 + Real.pi^2/6)
    (hM3 : kernelMoment 3 0 = 9/8 + 5*Real.pi^2/8)
    (hB1 : bMoment 1 0 = -1/(2*Real.pi^2))
    (hB2 : bMoment 2 0 = (1-Real.pi^2)/(4*Real.pi^2))
    (hB3 : bMoment 3 0 = -1/4-1/(8*Real.pi^2))
    (hB4 : bMoment 4 0 = (Real.pi^4-5*Real.pi^2+1)/(16*Real.pi^2))
    (ht1 : theta 0 1 = Real.pi^2/6)
    (ht2 : theta 0 2 = 7*Real.pi^4/360) :
    transportGamma 2 0 = 7/48 - 3/(4*Real.pi^2) + 1/Real.pi^4 ∧
      transportGamma 3 0 = 7/48 - 1/(4*Real.pi^2) + 3/Real.pi^4 := by
  have ht0 := Analysis.theta_zero_closed 0 ⟨le_rfl, y₀_pos.le⟩
  obtain ⟨h30, h31, h32, h33⟩ := cubicIncrement_coefficients_from_evaluations 3 0
  obtain ⟨h40, h41, h42, h43⟩ := cubicIncrement_coefficients_from_evaluations 4 0
  constructor <;> unfold transportGamma sigmaB
  all_goals norm_num only [Nat.reduceAdd]
  · rw [h30, h31, h32, h33]
    norm_num [cubicIncrement, exceptionalIncrement,
      rInfinity, sInfinity, transportBeta, alpha, weight,
      hA, hT, hM1, hM2, hM3, hB1, hB2, hB3, hB4, ht0, ht1, ht2,
      Finset.sum_range_succ]
    field_simp [Real.pi_ne_zero]
    ring
  · rw [h40, h41, h42, h43]
    norm_num [cubicIncrement, exceptionalIncrement,
      rInfinity, sInfinity, transportBeta, alpha, weight,
      hA, hT, hM1, hM2, hM3, hB1, hB2, hB3, hB4, ht0, ht1, ht2,
      Finset.sum_range_succ]
    field_simp [Real.pi_ne_zero]
    ring

set_option maxHeartbeats 1200000 in
lemma genusCoefficient_two_two_zero_of_kernel_values (P : PsiTheory)
    (hA : A 0 = 1 / Real.pi^2) (hT : Theta 0 = 2)
    (hM1 : moment₁ 0 = 3/2)
    (hM2 : kernelMoment 2 0 = 5/4 + Real.pi^2/6)
    (hM3 : kernelMoment 3 0 = 9/8 + 5*Real.pi^2/8)
    (ht1 : theta 0 1 = Real.pi^2/6)
    (ht2 : theta 0 2 = 7*Real.pi^4/360) :
    genusCoefficient P 0 2 2 = -1/8-10/(3*Real.pi^2)+4/Real.pi^4 := by
  have hY : (0 : ℝ) ∈ Set.Icc 0 y₀ := ⟨le_rfl, y₀_pos.le⟩
  have ht0 := Analysis.theta_zero_closed 0 hY
  rw [genusCoefficient_two_two P 0 hY, smallW_torus_two P 0 hY]
  have hp := secondProfile_head_finite 1 1 0 hY
  norm_num only [List.replicate_succ, List.replicate_zero, Nat.reduceAdd,
    Nat.cast_one, Nat.one_le_ofNat, ite_true, Nat.reduceLeDiff, ite_false,
    sub_zero, cubicPrimitive, one_pow, sub_self, mul_zero, zero_add, mul_one] at hp
  rw [hp, (cubicIncrement_coefficients_from_evaluations 2 0).1]
  norm_num [cubicIncrement, exceptionalIncrement, rInfinity, sInfinity,
    transportBeta, alpha, weight, hA, hT, hM1, hM2, hM3, ht0, ht1, ht2,
    Finset.sum_range_succ]
  field_simp [Real.pi_ne_zero]
  ring

lemma moment_one_zero_for_coefficients : moment₁ 0 = 3/2 := by
  have he := Analysis.first_weight_moment_kernel_deriv 0 ⟨le_rfl, y₀_pos.le⟩
  change moment₁ 0 = _ at he
  have hd : deriv (barK 0) 1 = -(1/2 : ℂ) := by
    simpa only [iteratedDeriv_one] using Analysis.barK_zero_jet_one
  rw [hd, Analysis.barK_zero_jet_two] at he
  norm_num at he
  exact he

lemma transportBeta_zero_parameter_proved (p : ℕ) :
    transportBeta p 0 = (4-2*(p : ℝ))/Real.pi^2-1/2 := by
  rw [transportBeta, A_zero_parameter, Theta_zero_parameter,
    moment_one_zero_for_coefficients]
  ring

lemma alpha_zero_parameter_proved (p : ℕ) :
    alpha p 0 = (4*(p : ℝ)-6)/Real.pi^2 := by
  rw [alpha, A_zero_parameter, Theta_zero_parameter,
    moment_one_zero_for_coefficients]
  ring

lemma cuspCoefficient_two_first_zero (P : PsiTheory) :
    cuspCoefficient P 0 2 1 = 1/2 := by
  rw [cuspCoefficient_one P 2 0 ⟨le_rfl, y₀_pos.le⟩,
    transportBeta_zero_parameter_proved]
  norm_num

lemma cuspCoefficient_three_first_zero (P : PsiTheory) :
    cuspCoefficient P 0 3 1 = 1/2+2/Real.pi^2 := by
  rw [cuspCoefficient_one P 3 0 ⟨le_rfl, y₀_pos.le⟩,
    transportBeta_zero_parameter_proved]
  norm_num
  ring

lemma genusCoefficient_two_first_zero (P : PsiTheory) :
    genusCoefficient P 0 2 1 = -2/Real.pi^2 := by
  rw [genusCoefficient_one P 2 0 ⟨le_rfl, y₀_pos.le⟩,
    alpha_zero_parameter_proved]
  norm_num
  ring

lemma genusCoefficient_two_second_zero (P : PsiTheory) :
    genusCoefficient P 0 2 2 = -1/8-10/(3*Real.pi^2)+4/Real.pi^4 :=
  genusCoefficient_two_two_zero_of_kernel_values P A_zero_parameter
    Theta_zero_parameter moment_one_zero_for_coefficients
    kernelMoment_two_zero kernelMoment_three_zero
    Analysis.theta_one_zero_parameter Analysis.theta_two_zero_parameter

lemma transportGamma_two_three_zero :
    transportGamma 2 0 = 7/48-3/(4*Real.pi^2)+1/Real.pi^4 ∧
      transportGamma 3 0 = 7/48-1/(4*Real.pi^2)+3/Real.pi^4 :=
  transportGamma_two_three_zero_of_kernel_values A_zero_parameter
    Theta_zero_parameter moment_one_zero_for_coefficients
    kernelMoment_two_zero kernelMoment_three_zero
    bMoment_one_zero bMoment_two_zero bMoment_three_zero bMoment_four_zero
    Analysis.theta_one_zero_parameter Analysis.theta_two_zero_parameter

lemma cuspCoefficient_two_second_zero (P : PsiTheory) :
    cuspCoefficient P 0 2 2 = 5/48+3/(4*Real.pi^2)-1/Real.pi^4 := by
  have he := transportCoefficient_one_algebra P 2 0
  rw [transportCoefficient_one P 2 0 ⟨le_rfl, y₀_pos.le⟩,
    cuspCoefficient_two_first_zero P, transportGamma_two_three_zero.1] at he
  linarith only [he]

lemma cuspCoefficient_three_second_zero (P : PsiTheory) :
    cuspCoefficient P 0 3 2 = 5/48+9/(4*Real.pi^2)+1/Real.pi^4 := by
  have he := transportCoefficient_one_algebra P 3 0
  rw [transportCoefficient_one P 3 0 ⟨le_rfl, y₀_pos.le⟩,
    cuspCoefficient_three_first_zero P, transportGamma_two_three_zero.2] at he
  have hv : cuspCoefficient P 0 3 2 = (1/2+2/Real.pi^2)^2-
      (7/48-1/(4*Real.pi^2)+3/Real.pi^4) := by linarith only [he]
  rw [hv]
  field_simp [Real.pi_ne_zero]
  ring

end WP.HigherOrder
