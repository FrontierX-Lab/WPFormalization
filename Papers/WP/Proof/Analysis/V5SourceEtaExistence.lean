import Papers.WP.Proof.Analysis.V5SourceEtaEquation

noncomputable section
namespace WP.Analysis.V5
open Filter
open scoped Topology

lemma exists_source_phase_eta (S x Q : ℂ → ℂ) (hS : AnalyticAt ℂ S 0)
    (hx : AnalyticAt ℂ x 0) (hQ : AnalyticAt ℂ Q 0) (hx0 : x 0 = 0) (hQne : Q 0 ≠ 0) :
    ∃ η : ℂ × ℂ → ℂ, AnalyticAt ℂ η 0 ∧ η 0 = iteratedDeriv 2 S 0/2 ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 0,
        Summable (sourceEtaTail x Q v (η v)) ∧ sourceEtaEquation S x Q v (η v) = 0 := by
  obtain ⟨η,hη,hη0,hηE⟩ := exists_poisson_phase_eta x Q (sourceSecondIntegral S x) sourceLogKernel
    hx hQ (sourceSecondIntegral_analytic S x hS hx hx0) sourceLogKernel_analytic hx0 hQne
  refine ⟨η,hη,hη0.trans (sourceSecondIntegral_zero S x hx0),?_⟩
  let arg : ℂ × ℂ → ℂ := fun v => (v.1-x v.2)*η v/Q v.2
  have hxc : ContinuousAt (fun v : ℂ × ℂ => x v.2) 0 :=
    hx.continuousAt.comp (f := fun v : ℂ × ℂ => v.2) continuous_snd.continuousAt
  have hQc : ContinuousAt (fun v : ℂ × ℂ => Q v.2) 0 :=
    hQ.continuousAt.comp (f := fun v : ℂ × ℂ => v.2) continuous_snd.continuousAt
  have hac : ContinuousAt arg 0 :=
    ((continuous_fst.continuousAt.sub hxc).mul hη.continuousAt).div hQc hQne
  have ht : Tendsto arg (𝓝 0) (𝓝 0) := by
    simpa only [arg,Prod.fst_zero,Prod.snd_zero,hx0,sub_self,zero_mul,zero_div] using hac.tendsto
  filter_upwards [hηE,ht.eventually (Metric.ball_mem_nhds (0:ℂ) zero_lt_one)] with v he hnorm
  have hn : ‖arg v‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hnorm
  have hs := sourceEtaTail_hasSum x Q v (η v) hn
  refine ⟨hs.summable,?_⟩
  dsimp only [sourceEtaEquation]
  rw [hs.tsum_eq]
  simpa only [mul_assoc] using he

end WP.Analysis.V5
