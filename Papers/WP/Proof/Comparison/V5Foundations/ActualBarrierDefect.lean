import Papers.WP.Proof.Comparison.V5Foundations.ActualComparisonWalk
import Papers.WP.Proof.Comparison.V5Foundations.ActualComparisonWalkDefinitions
import Papers.WP.Proof.Comparison.LowerProof
/-! Ordinary finite induction for the actual stopped comparison walk.
The normalized potential bound is derived from true raw-weight bounds. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsBarrierProof
open Set
open WP.V5.Task2.Foundations

lemma actual_linear_mass_pos (Y : ℝ) (hY : Y ∈ Icc 0 y₀)
    (x : ComparisonState) (hx : ¬x.terminal) : 0 < linearMass Y x :=
  (Real.exp_pos _).trans_le (x.linear_weight_mass_lower Y hY hx)

lemma actual_probability_sum (Y : ℝ) (hY : Y ∈ Icc 0 y₀)
    (x : ComparisonState) (hx : ¬x.terminal) : (∑ i,linearProbability Y x i)=1 := by
  simp_rw [linearProbability]
  rw [←Finset.sum_div]
  exact div_self (actual_linear_mass_pos Y hY x hx).ne'

lemma actual_probability_nonneg (Y : ℝ) (hY : Y ∈ Icc 0 y₀)
    (x : ComparisonState) (hx : ¬x.terminal) (i : x.linearIndex) :
    0 ≤ linearProbability Y x i :=
  div_nonneg (x.linearWeight_nonneg Y hY i) (actual_linear_mass_pos Y hY x hx).le

lemma actual_probability_potential (Y : ℝ) (hY : Y ∈ Icc 0 y₀)
    (x : ComparisonState) (hx : ¬x.terminal) :
    (∑ i,linearProbability Y x i*(2:ℝ)^((x.linearChild i).zeroCount)) ≤
      (2:ℝ)^x.zeroCount+(2:ℝ)^26 := by
  simp_rw [linearProbability,div_mul_eq_mul_div]
  rw [←Finset.sum_div]
  apply (div_le_iff₀ (actual_linear_mass_pos Y hY x hx)).mpr
  simpa only [linearMass,mul_comm] using x.linear_weight_potential_bound Y hY hx

lemma actual_barrier_defect (Y : ℝ) (hY : Y ∈ Icc 0 y₀) (n : ℕ) (b : ℝ)
    (x : ComparisonState) :
    1-linearBarrierSurvival Y n b x ≤
      ((2:ℝ)^x.zeroCount+(n:ℝ)*(2:ℝ)^26)/Real.rpow 2 b := by
  have hd : 0 < Real.rpow 2 b := Real.rpow_pos_of_pos (by norm_num) _
  have hout (m : ℕ) (z : ComparisonState) (hz : ¬(z.zeroCount:ℝ) ≤ b) :
      (1:ℝ) ≤ ((2:ℝ)^z.zeroCount+(m:ℝ)*(2:ℝ)^26)/Real.rpow 2 b := by
    apply (le_div_iff₀ hd).mpr
    have he : Real.rpow 2 b ≤ (2:ℝ)^z.zeroCount := by
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt (lt_of_not_ge hz))
    nlinarith [show 0 ≤ (m:ℝ)*(2:ℝ)^26 by positivity]
  induction n generalizing x with
  | zero =>
    rw [linearBarrierSurvival_zero]
    split_ifs with hb
    · simp only [sub_self,Nat.cast_zero,zero_mul,add_zero]
      positivity
    · simpa only [sub_zero,Nat.cast_zero,zero_mul,add_zero] using hout 0 x hb
  | succ n ih =>
    classical
    rw [linearBarrierSurvival_succ]
    split_ifs with hb ht
    · simp only [sub_self]
      positivity
    · have hsum := actual_probability_sum Y hY x ht
      have he : 1-(∑ i,linearProbability Y x i*linearBarrierSurvival Y n b (x.linearChild i)) =
          ∑ i,linearProbability Y x i*(1-linearBarrierSurvival Y n b (x.linearChild i)) := by
        simp_rw [mul_sub,mul_one]
        rw [Finset.sum_sub_distrib,hsum]
      rw [he]
      calc _ ≤ ∑ i,linearProbability Y x i*
                 (((2:ℝ)^((x.linearChild i).zeroCount)+(n:ℝ)*(2:ℝ)^26)/Real.rpow 2 b) :=
                 Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih (x.linearChild i))
                   (actual_probability_nonneg Y hY x ht i))
           _ = ((∑ i,linearProbability Y x i*(2:ℝ)^((x.linearChild i).zeroCount))+
                 (n:ℝ)*(2:ℝ)^26)/Real.rpow 2 b := by
                 simp_rw [←mul_div_assoc,mul_add]
                 rw [←Finset.sum_div,Finset.sum_add_distrib,←Finset.sum_mul,hsum,one_mul]
           _ ≤ (((2:ℝ)^x.zeroCount+(2:ℝ)^26)+(n:ℝ)*(2:ℝ)^26)/Real.rpow 2 b :=
                 div_le_div_of_nonneg_right (by linarith [actual_probability_potential Y hY x ht]) hd.le
           _ = _ := by push_cast;ring
    · simpa only [sub_zero] using hout (n+1) x hb

end WP.V5.FoundationsBarrierProof
