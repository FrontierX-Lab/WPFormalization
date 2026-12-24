import Papers.WP.Proof.HigherOrder.V5GaussianSecondQuotient

set_option maxHeartbeats 3000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma gaussian_square_factor_axis_value (A G : ℂ → ℂ) (hG : AnalyticAt ℂ G 0)
    (he : A =ᶠ[𝓝 0] (fun u : ℂ => u^2*G u))
    (hsecond : iteratedDeriv 2 A 0=-1) : G 0=-(1/2:ℂ) := by
  have hj := he.iteratedDeriv_eq 2
  rw [iteratedDeriv_fun_mul (by fun_prop) hG.contDiffAt] at hj
  norm_num [Finset.sum_range_succ,iteratedDeriv_fun_pow_zero,iteratedDeriv_zero,hsecond] at hj
  linear_combination -hj/2

/-- The literal integral quotient is jointly analytic, including the entire
zero-angle axis. This identifies it with the actual local Hadamard quotient. -/
lemma gaussian_second_quotient_analytic (V : Set ℂ) (hV : IsOpen V)
    (r : ℝ) (_hr : 0 < r) (A : ℂ × ℂ → ℂ)
    (hA : AnalyticOnNhd ℂ A (V ×ˢ Metric.ball 0 r))
    (hjet : ∀ Y ∈ V, A (Y,0)=0 ∧ deriv (fun u : ℂ => A (Y,u)) 0=0 ∧
      iteratedDeriv 2 (fun u : ℂ => A (Y,u)) 0=-1) :
    AnalyticOnNhd ℂ (gaussianSecondQuotient A) (V ×ˢ Metric.ball 0 r) := by
  have hfactor (Y : ℂ) (hY : Y ∈ V) (u : ℂ) (hu : u ∈ Metric.ball (0:ℂ) r) :=
    gaussian_second_quotient_factor V r A hA (fun Y hY => ⟨(hjet Y hY).1,(hjet Y hY).2.1⟩) Y hY u hu
  intro v hv
  by_cases hzero : v.2=0
  · rcases v with ⟨Y,u⟩
    dsimp only at hzero
    subst u
    let B : ℂ × ℂ → ℂ := fun v => A (Y+v.1,v.2)
    have hBa : AnalyticAt ℂ B (0,0) := (hA (Y,0) hv).comp_of_eq
      ((analyticAt_const.add analyticAt_fst).prod analyticAt_snd) (by simp)
    have hshift : Tendsto (fun Z : ℂ => Y+Z) (𝓝 0) (𝓝 Y) := by
      simpa only [add_zero] using (show ContinuousAt (fun Z : ℂ => Y+Z) 0 by fun_prop).tendsto
    have hB0 : ∀ᶠ Z : ℂ in 𝓝 0, B (Z,0)=0 := by
      filter_upwards [hshift.eventually (hV.mem_nhds hv.1)] with Z hZ
      exact (hjet _ hZ).1
    have hBd : ∀ᶠ Z : ℂ in 𝓝 0, deriv (fun u : ℂ => B (Z,u)) 0=0 := by
      filter_upwards [hshift.eventually (hV.mem_nhds hv.1)] with Z hZ
      exact (hjet _ hZ).2.1
    obtain ⟨G,hGa,hfac⟩ := exists_analytic_parameter_square_factor B hBa hB0 hBd
    let H : ℂ × ℂ → ℂ := fun v => G (v.1-Y,v.2)
    have hbackA : AnalyticAt ℂ (fun v : ℂ × ℂ => (v.1-Y,v.2)) (Y,0) :=
      (analyticAt_fst.sub analyticAt_const).prod analyticAt_snd
    have hback0 : ((Y,(0:ℂ)).1-Y,(Y,(0:ℂ)).2)=(0,0) := by simp
    have hHa : AnalyticAt ℂ H (Y,0) := hGa.comp_of_eq hbackA hback0
    have hbackT : Tendsto (fun v : ℂ × ℂ => (v.1-Y,v.2)) (𝓝 (Y,0)) (𝓝 ((0,0):ℂ × ℂ)) := by
      simpa only [hback0] using hbackA.continuousAt.tendsto
    have hfacA : ∀ᶠ v : ℂ × ℂ in 𝓝 (Y,0), A v=v.2^2*H v := by
      filter_upwards [hbackT.eventually hfac] with v hv
      simpa only [B,H,add_sub_cancel,Prod.mk.eta] using hv
    have haxisT : Tendsto (fun v : ℂ × ℂ => (v.1,(0:ℂ))) (𝓝 (Y,0)) (𝓝 (Y,(0:ℂ))) :=
      (show ContinuousAt (fun v : ℂ × ℂ => (v.1,(0:ℂ))) (Y,0) by fun_prop).tendsto
    apply hHa.congr
    filter_upwards [hfacA,haxisT.eventually hfacA.eventually_nhds,
      haxisT.eventually hHa.eventually_analyticAt,
      (hV.prod Metric.isOpen_ball).mem_nhds hv] with v hf hfloc hHaxis hv
    by_cases hu : v.2=0
    · have hcurve : Tendsto (fun u : ℂ => (v.1,u)) (𝓝 0) (𝓝 (v.1,(0:ℂ))) :=
        (show ContinuousAt (fun u : ℂ => (v.1,u)) 0 by fun_prop).tendsto
      have hs : (fun u : ℂ => A (v.1,u)) =ᶠ[𝓝 0]
          (fun u : ℂ => u^2*H (v.1,u)) := hcurve.eventually hfloc
      have hHv := gaussian_square_factor_axis_value _ _ hHaxis.curry_right hs (hjet v.1 hv.1).2.2
      have hvzero : v=(v.1,0) := Prod.ext rfl hu
      rw [hvzero,hHv,gaussian_second_quotient_axis A v.1 (hjet v.1 hv.1).2.2]
    · exact (mul_left_cancel₀ (pow_ne_zero 2 hu)
        ((hf.symm).trans (hfactor v.1 hv.1 v.2 hv.2)))
  · have hqa : AnalyticAt ℂ (fun v : ℂ × ℂ => A v/v.2^2) v :=
      (hA v hv).div (analyticAt_snd.pow 2) (pow_ne_zero 2 hzero)
    apply hqa.congr
    have hn : ∀ᶠ w : ℂ × ℂ in 𝓝 v, w.2 ≠ 0 := continuous_snd.continuousAt.eventually_ne hzero
    filter_upwards [(hV.prod Metric.isOpen_ball).mem_nhds hv,hn] with w hw hne
    rw [hfactor w.1 hw.1 w.2 hw.2]
    simp only [mul_div_cancel_left₀ _ (pow_ne_zero 2 hne)]

end WP.HigherOrder.V5
