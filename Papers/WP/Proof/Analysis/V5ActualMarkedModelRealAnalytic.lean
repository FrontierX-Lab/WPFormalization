import Papers.WP.Proof.HigherOrder.V5ActualCanonicalTwoSidedTrace
import Papers.WP.Proof.Analysis.FiniteAnalyticPolynomial

set_option maxHeartbeats 1600000
noncomputable section
namespace WP.Analysis.V5
open Set Filter
open scoped Topology

lemma real_rpow_analyticAt_of_pos (f : ℝ → ℝ) (x c : ℝ)
    (hf : AnalyticAt ℝ f x) (hpos : 0 < f x) : AnalyticAt ℝ (fun y => Real.rpow (f y) c) x := by
  have hfc : AnalyticAt ℝ (fun y => (f y:ℂ)) x := (Complex.ofRealCLM.analyticAt _).comp hf
  have hlog0 : AnalyticAt ℝ Complex.log (f x:ℂ) :=
    (analyticAt_clog (show (f x:ℂ) ∈ Complex.slitPlane from Or.inl hpos)).restrictScalars
  have hlog : AnalyticAt ℝ (fun y => Complex.log (f y:ℂ)) x :=
    hlog0.comp (f := fun y => (f y:ℂ)) hfc
  have hex : AnalyticAt ℝ (fun y => Complex.exp ((c:ℂ)*Complex.log (f y:ℂ))) x :=
    ((Complex.differentiable_exp.analyticAt _).restrictScalars).comp (analyticAt_const.mul hlog)
  have hre : AnalyticAt ℝ (fun y => (Complex.exp ((c:ℂ)*Complex.log (f y:ℂ))).re) x :=
    (Complex.reCLM.analyticAt _).comp hex
  apply hre.congr
  filter_upwards [hf.continuousAt.tendsto.eventually (eventually_gt_nhds hpos)] with y hy
  rw [←Complex.ofReal_log hy.le,←Complex.ofReal_mul,←Complex.ofReal_exp,Complex.ofReal_re,
    Real.rpow_eq_pow,Real.rpow_def_of_pos hy]
  congr 1
  ring

lemma actual_A_and_Theta_real_analytic (P : PsiTheory) (Y : ℝ) (hY : Y ∈ Ico (0:ℝ) WP.y₀) :
    AnalyticAt ℝ WP.A Y ∧ AnalyticAt ℝ WP.Theta Y := by
  obtain ⟨Ω,R,ρ,C,M,hΩ,hΩv,hcover,hρ,hC,hM,hR,hunit,hraw,hR0,hRd,hA,hAb,hcoef,hbound,
    hcrit,hmom,hsmallA,hsmallB,hphysical⟩ := WP.HigherOrder.ComplexCanonical.common_complex_canonical_inputs
  have hYΩ := hcover Y ⟨hY.1,hY.2.le⟩
  have htrace := WP.HigherOrder.V5.canonical_inputs_two_sided_trace P Ω hΩ R hR hR0
    (fun z hz => (hunit z hz).1) hraw Y hY hYΩ
  constructor
  · apply WP.Analysis.analyticAt_real_of_complex_trace (WP.HigherOrder.ComplexCanonical.kernelA R) WP.A Y (hA _ hYΩ)
    exact htrace.mono (fun v hv => hv.2.1)
  · have hs : Summable (fun l : ℕ => C/ρ^l) := by
      have hh := WP.HigherOrder.ComplexCanonical.AnalyticCoefficients.geometric_polynomial_summable ρ hρ 0
      simpa only [pow_zero,one_div,div_eq_mul_inv,one_mul] using hh.mul_left C
    let Q : ℂ → ℂ := fun z => ∑' l : ℕ, WP.Analysis.complexWeightCoeff R l z
    have hQa : AnalyticOnNhd ℂ Q Ω :=
      (Complex.differentiableOn_tsum_of_summable_norm hs
        (fun l => ((hcoef l).2.1).differentiableOn) hΩ (fun l z hz => (hbound z hz l).2.1)).analyticOnNhd hΩ
    apply WP.Analysis.analyticAt_real_of_complex_trace Q WP.Theta Y (hQa _ hYΩ)
    have hΩr : ∀ᶠ v : ℝ in 𝓝 Y, (v:ℂ) ∈ Ω :=
      (Complex.continuous_ofReal.tendsto Y).eventually (hΩ.mem_nhds hYΩ)
    filter_upwards [htrace,hΩr,eventually_lt_nhds hY.2] with v hv hvΩ hvlt
    have hinputs := WP.HigherOrder.V5.actual_kernel_inputs_restrict_noncritical P R hR0 v hvlt.ne
      (WP.a_pos_before_y₀ v hvlt).ne' (hunit _ hvΩ).1 hv.1
    dsimp [Q,WP.Theta]
    rw [Complex.ofReal_tsum]
    congr 1
    funext l
    exact hinputs.2.1 l

lemma actual_marked_model_real_analytic (P : PsiTheory) (g p : ℕ) (Y : ℝ)
    (hY : Y ∈ Ico (0:ℝ) WP.y₀) : AnalyticAt ℝ (WP.markedModel g p) Y := by
  obtain ⟨hA,hΘ⟩ := actual_A_and_Theta_real_analytic P Y hY
  have hr := first_root_real_analytic_on_open_domain Y (WP.Analysis.stationaryParameterDomain_contains Y hY)
  have hrp := WP.r_pos Y hY
  have ha : AnalyticAt ℝ WP.a Y := by
    apply WP.Analysis.analyticAt_real_of_complex_trace (deriv WP.X) WP.a Y (WP.X_differentiable.analyticAt Y).deriv
    exact Filter.Eventually.of_forall WP.derivX_ofReal
  have hZ : AnalyticAt ℝ WP.Z Y := (hA.mul ha).mul (real_rpow_analyticAt_of_pos WP.r Y (3/2) hr hrp)
  have hZne : WP.Z Y ≠ 0 := (WP.Analysis.marked_Z_pos Y hY).ne'
  have hroot : AnalyticAt ℝ (fun v => Real.sqrt (WP.A v*WP.Theta v)) Y :=
    WP.Analysis.real_sqrt_analyticAt_of_pos _ Y (hA.mul hΘ)
      (mul_pos (WP.Analysis.marked_A_pos Y ⟨hY.1,hY.2.le⟩) (WP.Analysis.marked_Theta_pos Y ⟨hY.1,hY.2.le⟩))
  unfold WP.markedModel
  exact ((analyticAt_const.mul ((hZ.inv hZne).pow _)).mul
    (real_rpow_analyticAt_of_pos WP.r Y ((p:ℝ)/2) hr hrp)).mul hroot

end WP.Analysis.V5
