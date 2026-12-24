import Papers.WP.Proof.Probability.V5CoefficientStandardizedLaw
import Papers.WP.Proof.Volumes.MarkedCharacteristicCore
import Papers.WP.Proof.Analysis.RatioSaddleCurvature

/-! The original standardized coefficient characteristic functions converge
on every source sequence. No law limit is a premise. -/
noncomputable section
namespace WP.V5.Stage1.CoefficientCLT
open WP WP.Analysis Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

lemma mean_le_eulerPsi (x : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical) : Psi x ≤ euler Psi x := by
  have hy := inverseY_branch x ⟨hx.1.le,hx.2⟩
  have hb := ratioSaddleDefect_lower (inverseY x) hy.1
  have hv := ratioSaddle_variance_formula (inverseY x) hy.1
  rw [hy.2] at hv
  rw [hv]
  nlinarith [mul_nonneg (show 0 ≤ ratioSaddleDefect (inverseY x) by linarith) (sq_nonneg (Psi x))]

lemma minimum_scale_tendsto (gs : ℕ → ℕ) (xs : ℕ → ℝ) (p : ℕ)
    (hh : Tendsto (fun n => (complexity (gs n) p:ℝ)) atTop atTop)
    (hμ : Tendsto (fun n => (complexity (gs n) p:ℝ)*Psi (xs n)) atTop atTop) :
    Tendsto (fun n => min (complexity (gs n) p:ℝ)
      ((complexity (gs n) p:ℝ)*Psi (xs n))) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hh.eventually (eventually_ge_atTop b),hμ.eventually (eventually_ge_atTop b)] with n h1 h2
  exact le_min h1 h2

lemma actual_characteristic_tendsto (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (gs : ℕ → ℕ) (xs : ℕ → ℝ) (hx : ∀ n, xs n ∈ Ioo (0:ℝ) xCritical)
    (hh : Tendsto (fun n => (complexity (gs n) p:ℝ)) atTop atTop)
    (hμ : Tendsto (fun n => (complexity (gs n) p:ℝ)*Psi (xs n)) atTop atTop) (t : ℝ) :
    Tendsto (fun n => charFun (auxiliaryLaw P (gs n) p hp (xs n) (hx n) : Measure ℝ) t)
      atTop (𝓝 (Complex.exp (-(t:ℂ)^2/2))) := by
  obtain ⟨ρ,C,D,E,H,hρ,hC,hD,hE,hH,hcore⟩ := marked_characteristic_gaussian_core_bound P p hp
  let h : ℕ → ℝ := fun n => complexity (gs n) p
  let M : ℕ → ℝ := fun n => min (h n) (h n*Psi (xs n))
  let T : ℝ := max 1 |t|
  have hT : 1 ≤ T := le_max_left _ _
  have ht : |t| ≤ T := le_max_right _ _
  have hMt : Tendsto M atTop atTop := minimum_scale_tendsto gs xs p hh hμ
  have hRoot : Tendsto (fun n => Real.sqrt (M n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hMt
  have hsmalllim : Tendsto (fun n => 4*C*T^3/(ρ*Real.sqrt (M n))) atTop (𝓝 0) :=
    (hRoot.const_mul_atTop hρ).const_div_atTop _
  let B : ℕ → ℝ := fun n => 4*D*Real.sqrt (E/h n)*Real.exp (256*C*T^2)+
    (8*C*D*T^3+4*D*T)/(ρ*Real.sqrt (M n))
  have hB : Tendsto B atTop (𝓝 0) := by
    have hs := (hh.const_div_atTop E).sqrt
    have hz := (hRoot.const_mul_atTop hρ).const_div_atTop (8*C*D*T^3+4*D*T)
    simpa only [B,Real.sqrt_zero,mul_zero,zero_mul,zero_add] using
      ((hs.const_mul (4*D)).mul_const (Real.exp (256*C*T^2))).add hz
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) _ hB
  filter_upwards [hh.eventually (eventually_ge_atTop H),
    hMt.eventually (eventually_ge_atTop 1),
    hRoot.eventually (eventually_ge_atTop (max T (32*T/ρ))),
    hsmalllim.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))]
    with n hn hM hR hsmall
  have hnp : 0 < h n := hH.trans_le hn
  have hN : 0 < complexity (gs n) p := by
    have hNR : (0:ℝ) < (complexity (gs n) p:ℝ) := hnp
    exact_mod_cast hNR
  have hs : Stable (gs n) p := by unfold Stable complexity at *; omega
  have hMp : 0 < M n := zero_lt_one.trans_le hM
  have hwindow : 32*T ≤ ρ*Real.sqrt (M n) := by
    have hb := (le_max_right T (32*T/ρ)).trans hR
    simpa only [mul_comm] using (div_le_iff₀ hρ).mp hb
  have hsigma : Real.sqrt (M n) ≤ Real.sqrt (h n*euler Psi (xs n)) := by
    apply Real.sqrt_le_sqrt
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (mean_le_eulerPsi (xs n) (hx n)) hnp.le)
  have hperiod : |t| ≤ Real.pi*Real.sqrt (h n*euler Psi (xs n)) := by
    have hTroot : T ≤ Real.sqrt (M n) := (le_max_left T (32*T/ρ)).trans hR
    have hbase : |t| ≤ Real.sqrt (h n*euler Psi (xs n)) := ht.trans (hTroot.trans hsigma)
    have hnonneg := Real.sqrt_nonneg (h n*euler Psi (xs n))
    nlinarith [Real.pi_gt_three]
  rw [auxiliaryLaw,dite_eq_left hs,actualLaw_charFun,
    ←scaledMarkedFourier_eq_real_centered P (gs n) p (xs n) t hperiod]
  exact hcore (gs n) hs hn (xs n) (hx n) hMp T hT hwindow hsmall.le t ht

end WP.V5.Stage1.CoefficientCLT
