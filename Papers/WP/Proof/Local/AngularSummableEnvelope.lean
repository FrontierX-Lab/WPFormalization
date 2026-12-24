import Papers.WP.Proof.Local.AngularStepMoments

/-! Uniform square domination of all finite rewards up to the physical stopping length. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

open FixedCutProduct StationaryNoncoboundary
open RootCone SourceTail ProbabilityTheory
open WP.V5.Brownian.SpineCut
open OrdinaryOffspring
open StationaryPath StationaryLabelL2 FixedStartTail
open WP.Probability.SpineClassicalProposal

theorem weighted_square_le {i n : ℕ} (hi : i < n) (x : ℝ) :
    (n : ℝ) * x^2 ≤ (n : ℝ)^4 + fourthWeight i * x^4 := by
  let t := (i : ℝ)+1
  have ht : 0 < t := by unfold t; positivity
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hl : t ≤ (n : ℝ) := by
    simpa only [t,Nat.cast_add,Nat.cast_one] using
      (Nat.cast_le (α := ℝ)).mpr (show i+1 ≤ n from hi)
  have ha := pow_le_pow_left₀ (mul_nonneg hn ht.le)
    (mul_le_mul_of_nonneg_left hl hn) 2
  have hf : fourthWeight i * x^4 = (x^2 / t)^2 := by
    unfold fourthWeight
    rw [div_pow]
    unfold t
    ring
  have ht' : (n : ℝ)*t*(x^2/t) = (n : ℝ)*x^2 := by field_simp
  rw [hf,← ht']
  nlinarith [sq_nonneg ((n : ℝ)*t - x^2/t),sq_nonneg ((n : ℝ)*t),sq_nonneg (x^2/t)]

theorem finite_reward_dominated (n : ℕ) (r a : ℕ → ℝ) (hr : ∀ i, |r i| ≤ |a i|) :
    (∑ i ∈ Finset.range n, r i)^2 ≤
      (n : ℝ)^5 + ∑ i ∈ Finset.range n, fourthWeight i * |a i|^4 := by
  have hs : (∑ i ∈ Finset.range n, r i)^2 ≤ (n : ℝ) * ∑ i ∈ Finset.range n, r i ^ 2 := by
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1 : ℝ)) r
  apply hs.trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range n, ((n : ℝ)^4 + fourthWeight i * |a i|^4) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := pow_le_pow_left₀ (abs_nonneg _) (hr i) 2
      rw [sq_abs] at h
      exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans
        (weighted_square_le (Finset.mem_range.mp hi) |a i|)
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring

def blockEnvelope (ω : Trajectory) := (cutLength ω : ℝ)^5 + fourthSum ω

theorem blockEnvelope_integrable (S : SourceFamily) :
    Integrable blockEnvelope (sourceKernel S halfType) :=
  (cutLength_moment S 5).add (fourthSum_integrable S)

end WP.V5.Brownian.BC.StationaryLabelPair
