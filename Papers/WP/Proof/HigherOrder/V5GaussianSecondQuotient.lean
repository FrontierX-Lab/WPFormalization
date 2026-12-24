import Papers.WP.Proof.HigherOrder.V5ActualGaussianPhaseFamily
import Papers.WP.Proof.Analysis.V5ComplexSegmentTaylor
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining3.GaussianDefinitions

set_option maxHeartbeats 2400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- The source's literal weighted second-derivative integral is the exact
removable square quotient on the whole common angle disk. -/
lemma gaussian_second_quotient_factor (V : Set ℂ) (r : ℝ) (A : ℂ × ℂ → ℂ)
    (hA : AnalyticOnNhd ℂ A (V ×ˢ Metric.ball 0 r))
    (hjet : ∀ Y ∈ V, A (Y,0)=0 ∧ deriv (fun u : ℂ => A (Y,u)) 0=0)
    (Y : ℂ) (hY : Y ∈ V) (u : ℂ) (hu : u ∈ Metric.ball (0:ℂ) r) :
    A (Y,u)=u^2*gaussianSecondQuotient A (Y,u) := by
  have hseg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      AnalyticAt ℂ (fun w : ℂ => A (Y,w)) (0+(t:ℂ)*(u-0)) := by
    have htu : (t:ℂ)*u ∈ Metric.ball (0:ℂ) r := by
      have hun : ‖u‖ < r := by simpa only [Metric.mem_ball,dist_zero_right] using hu
      have htun : ‖(t:ℂ)*u‖ ≤ ‖u‖ := by
        rw [norm_mul,Complex.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg u) ht.2
      simpa only [Metric.mem_ball,dist_zero_right] using htun.trans_lt hun
    simpa only [sub_zero,zero_add] using (hA (Y,(t:ℂ)*u) ⟨hY,htu⟩).curry_right
  have h := WP.Analysis.V5.complex_segment_second_integral (fun w : ℂ => A (Y,w)) 0 u hseg
  simpa only [(hjet Y hY).1,(hjet Y hY).2,sub_zero,mul_zero,zero_add,
    gaussianSecondQuotient] using h

lemma gaussian_second_quotient_axis (A : ℂ × ℂ → ℂ) (Y : ℂ)
    (hsecond : iteratedDeriv 2 (fun u : ℂ => A (Y,u)) 0=-1) :
    gaussianSecondQuotient A (Y,0)=-(1/2:ℂ) := by
  dsimp only [gaussianSecondQuotient]
  simp only [mul_zero,hsecond,mul_neg_one]
  rw [intervalIntegral.integral_neg]
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => s-s^2/2) (1-t) t := by
    convert! (hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2) using 1
    simp only [id_eq,Nat.cast_ofNat,mul_one]
    ring
  have hc : Continuous (fun t : ℝ => (1:ℂ)-(t:ℂ)) := by fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => by
      simpa only [Complex.ofReal_sub,Complex.ofReal_one] using (hd t).ofReal_comp)
    (hc.intervalIntegrable 0 1)
  norm_num at hFTC
  simp only [Complex.ofReal_sub,Complex.ofReal_one]
  linear_combination -hFTC

end WP.HigherOrder.V5
