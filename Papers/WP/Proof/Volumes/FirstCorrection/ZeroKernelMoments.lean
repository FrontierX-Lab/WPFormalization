import Papers.WP.Proof.Volumes.FirstCorrection.ZeroKernelJets
import Papers.WP.Proof.HigherOrder.BMoments

/-! Exact signed dilaton moments at parameter zero from the true entire kernel. -/
noncomputable section
namespace WP.HigherOrder
open WP.Analysis

lemma bMoment_zero_zero : bMoment 0 0 = 1/Real.pi^2 := by
  rw [bMoment_eq_stirling_jets]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond_succ_succ,
    barH_zero_parameter_iterated, barK_zero_jet_one, ← Complex.ofReal_pow]
  ring

lemma bMoment_one_zero : bMoment 1 0 = -1/(2*Real.pi^2) := by
  rw [bMoment_eq_stirling_jets]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond_succ_succ,
    barH_zero_parameter_iterated, barK_zero_jet_one, barK_zero_jet_two,
    ← Complex.ofReal_pow]
  ring

lemma bMoment_two_zero : bMoment 2 0 = (1-Real.pi^2)/(4*Real.pi^2) := by
  rw [bMoment_eq_stirling_jets]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond_succ_succ,
    barH_zero_parameter_iterated, barK_zero_jet_one, barK_zero_jet_two, barK_zero_jet_three,
    ← Complex.ofReal_pow]
  field_simp
  ring

lemma bMoment_three_zero : bMoment 3 0 = -1/4-1/(8*Real.pi^2) := by
  rw [bMoment_eq_stirling_jets]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond_succ_succ,
    barH_zero_parameter_iterated, barK_zero_jet_one, barK_zero_jet_two, barK_zero_jet_three,
    barK_zero_jet_four, ← Complex.ofReal_pow]
  field_simp
  ring

lemma bMoment_four_zero : bMoment 4 0 = (Real.pi^4-5*Real.pi^2+1)/(16*Real.pi^2) := by
  rw [bMoment_eq_stirling_jets]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond_succ_succ,
    barH_zero_parameter_iterated, barK_zero_jet_one, barK_zero_jet_two, barK_zero_jet_three,
    barK_zero_jet_four, barK_zero_jet_five, ← Complex.ofReal_pow]
  field_simp
  ring

end WP.HigherOrder
