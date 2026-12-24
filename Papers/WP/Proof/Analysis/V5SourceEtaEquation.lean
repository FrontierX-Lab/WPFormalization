import Papers.WP.Proof.Analysis.V5EtaEquationAnalytic
import Papers.WP.Proof.Analysis.V5SourcePhaseRemainder

noncomputable section
namespace WP.Analysis.V5
open Filter
open scoped Topology

lemma sourceEtaEquation_germ (S x Q : ℂ → ℂ)
    (hx : AnalyticAt ℂ x 0) (hQ : AnalyticAt ℂ Q 0)
    (hx0 : x 0 = 0) (hQne : Q 0 ≠ 0) (e0 : ℂ) :
    (fun p : (ℂ × ℂ) × ℂ => sourceEtaEquation S x Q p.1 p.2) =ᶠ[𝓝 ((0:ℂ × ℂ),e0)]
      poissonEtaEquation x Q (sourceSecondIntegral S x) sourceLogKernel := by
  let p0 : (ℂ × ℂ) × ℂ := (0,e0)
  let arg : ((ℂ × ℂ) × ℂ) → ℂ := fun p => (p.1.1-x p.1.2)*p.2/Q p.1.2
  have hv1 : ContinuousAt (fun p : (ℂ × ℂ) × ℂ => p.1.1) p0 :=
    (continuous_fst.comp continuous_fst).continuousAt
  have hv2 : ContinuousAt (fun p : (ℂ × ℂ) × ℂ => p.1.2) p0 :=
    (continuous_snd.comp continuous_fst).continuousAt
  have hxc : ContinuousAt (fun p : (ℂ × ℂ) × ℂ => x p.1.2) p0 := hx.continuousAt.comp (f := fun p : (ℂ × ℂ) × ℂ => p.1.2) hv2
  have hQc : ContinuousAt (fun p : (ℂ × ℂ) × ℂ => Q p.1.2) p0 := hQ.continuousAt.comp (f := fun p : (ℂ × ℂ) × ℂ => p.1.2) hv2
  have ha : ContinuousAt arg p0 := ((hv1.sub hxc).mul continuous_snd.continuousAt).div hQc hQne
  have ht : Tendsto arg (𝓝 p0) (𝓝 0) := by simpa only [arg,p0,Prod.fst_zero,Prod.snd_zero,hx0,sub_self,zero_mul,zero_div] using ha.tendsto
  filter_upwards [ht.eventually (Metric.ball_mem_nhds (0:ℂ) zero_lt_one)] with p hp
  have hn : ‖arg p‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hp
  have hs := sourceEtaTail_hasSum x Q p.1 p.2 hn
  dsimp only [sourceEtaEquation,poissonEtaEquation]
  rw [hs.tsum_eq]
  ring

lemma sourceEtaEquation_analytic (S x Q : ℂ → ℂ) (hS : AnalyticAt ℂ S 0)
    (hx : AnalyticAt ℂ x 0) (hQ : AnalyticAt ℂ Q 0) (hx0 : x 0 = 0) (hQne : Q 0 ≠ 0) :
    AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => sourceEtaEquation S x Q p.1 p.2)
      ((0,0),iteratedDeriv 2 S 0/2) := by
  have hd := sourceSecondIntegral_analytic S x hS hx hx0
  have ha := poissonEtaEquation_analytic x Q _ sourceLogKernel hx hQ hd sourceLogKernel_analytic hx0 hQne
  have he := sourceEtaEquation_germ S x Q hx hQ hx0 hQne (sourceSecondIntegral S x 0)
  have ha' := ha.congr he.symm
  simpa only [Prod.mk_zero_zero,sourceSecondIntegral_zero S x hx0] using ha'

lemma sourceEtaEquation_zero (S x Q : ℂ → ℂ) (hx0 : x 0 = 0) :
    sourceEtaEquation S x Q (0,0) (iteratedDeriv 2 S 0/2) = 0 := by
  rw [Prod.mk_zero_zero]
  simp only [sourceEtaEquation,Prod.snd_zero,zero_mul,add_zero,sourceSecondIntegral_zero S x hx0,sub_self]

lemma sourceEtaEquation_derivative (S x Q : ℂ → ℂ) :
    deriv (fun e : ℂ => sourceEtaEquation S x Q (0,0) e) (iteratedDeriv 2 S 0/2) = -1 := by
  have he : (fun e : ℂ => sourceEtaEquation S x Q (0,0) e) =
      fun e : ℂ => sourceSecondIntegral S x 0-e := by funext e; simp only [Prod.mk_zero_zero,sourceEtaEquation,zero_mul,add_zero]
  rw [he]
  simpa only [Pi.sub_def,id_eq,zero_sub] using
    ((hasDerivAt_const (iteratedDeriv 2 S 0/2) (sourceSecondIntegral S x 0)).sub
      (hasDerivAt_id (iteratedDeriv 2 S 0/2))).deriv

end WP.Analysis.V5
