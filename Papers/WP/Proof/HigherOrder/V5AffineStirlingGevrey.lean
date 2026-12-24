import Papers.WP.Proof.Analysis.V5GevreyOneLinearOperations
import Papers.WP.Proof.HigherOrder.V5AffineStirlingSeries
import Papers.WP.Proof.Analysis.GevreyOneLog
import Papers.WP.Proof.Analysis.GammaRatioGevrey
import Papers.WP.Proof.Analysis.PoissonStirlingLog
import Papers.WP.Proof.HigherOrder.EndpointInsertionMatching

noncomputable section
namespace WP.HigherOrder.V5
open Filter PowerSeries

def affineStirlingValue (a : ℚ) (h : ℝ) : ℝ :=
  Real.log (Real.Gamma (h+(a:ℝ)))-WP.Analysis.logGammaMain h-(a:ℝ)*Real.log h

lemma linear_log_gevrey (b : ℝ) :
    Analysis.GevreyOneAsymptotic (fun h : ℝ => Real.log (1+b/h)) (linearLogSeries b) := by
  have ha : AnalyticAt ℂ (fun z : ℂ => 1+(b:ℂ)*z) 0 :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hlin : Analysis.GevreyOneAsymptotic (fun h : ℝ => 1+b/h) (1+C b*PowerSeries.X) := by
    apply Analysis.GevreyOneAsymptotic.of_analytic_at_zero _ _ (fun z : ℂ => 1+(b:ℂ)*z)
      ha (by simpa using Analysis.endpointInsertion_taylor_linear b)
    intro h _
    push_cast
    ring
  exact Analysis.GevreyOneAsymptotic.log_unit _ _ hlin (by simp)

lemma affineStirlingSeries_zero : affineStirlingSeries 0 = -poissonStirlingLog := by
  have hz : gammaRatioLog 0 = 0 := by
    ext n
    simp [gammaRatioLog]
  simp [affineStirlingSeries,hz]

lemma affine_stirling_zero_gevrey :
    Analysis.GevreyOneAsymptotic (affineStirlingValue 0) (affineStirlingSeries 0) := by
  rw [affineStirlingSeries_zero]
  have he := Analysis.GevreyOneAsymptotic.neg _ _ Analysis.poissonLogNormalizer_gevrey_one
  convert he using 1
  funext h
  simp only [affineStirlingValue,Rat.cast_zero,add_zero,zero_mul,sub_zero,
    Analysis.poissonLogNormalizer,Analysis.logGammaMain]
  rw [Real.log_sqrt (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  ring

lemma affine_stirling_positive_gevrey (a : ℚ) (ha : 0 < a) :
    Analysis.GevreyOneAsymptotic (affineStirlingValue a) (affineStirlingSeries a) := by
  have hr : Analysis.GevreyOneAsymptotic
      (fun h : ℝ => Real.log (Real.Gamma (h+(a:ℝ)))-Real.log (Real.Gamma h)-(a:ℝ)*Real.log h)
      (gammaRatioLog a) := by
    obtain ⟨C,B,hC,hB,herr⟩ := Analysis.gammaRatioLog_uniform_gevrey_error a ha
    exact ⟨C,B,1,1,hC,hB,by norm_num,by norm_num,
      fun K h hh _ => herr K h (by linarith)⟩
  have he := Analysis.GevreyOneAsymptotic.add _ _ _ _
    (Analysis.GevreyOneAsymptotic.neg _ _ Analysis.poissonLogNormalizer_gevrey_one) hr
  change Analysis.GevreyOneAsymptotic _ (affineStirlingSeries a) at he
  apply Analysis.GevreyOneAsymptotic.congr _ _ _ he
  exact Filter.Eventually.of_forall (fun h => by
    dsimp [Analysis.poissonLogNormalizer,affineStirlingValue,Analysis.logGammaMain]
    rw [Real.log_sqrt (by positivity : (0:ℝ) ≤ 2*Real.pi)]
    ring)

lemma affine_stirling_down_gevrey (a : ℚ)
    (ha : Analysis.GevreyOneAsymptotic (affineStirlingValue a) (affineStirlingSeries a)) :
    Analysis.GevreyOneAsymptotic (affineStirlingValue (a-1)) (affineStirlingSeries (a-1)) := by
  have hs : affineStirlingSeries a + -linearLogSeries ((a-1:ℚ):ℝ) = affineStirlingSeries (a-1) := by
    have he := affineStirlingSeries_step (a-1)
    rw [sub_add_cancel] at he
    rw [he]
    ring
  have he := Analysis.GevreyOneAsymptotic.add _ _ _ _ ha
    (Analysis.GevreyOneAsymptotic.neg _ _ (linear_log_gevrey ((a-1:ℚ):ℝ)))
  rw [hs] at he
  apply Analysis.GevreyOneAsymptotic.congr _ _ _ he
  filter_upwards [eventually_ge_atTop (max 1 (2-(a:ℝ)))] with h hh
  have hh1 : 1 ≤ h := (le_max_left _ _).trans hh
  have hha : 2-(a:ℝ) ≤ h := (le_max_right _ _).trans hh
  have hp : 0 < h+(a:ℝ)-1 := by linarith
  have hq : 0 < h := by linarith
  have hg : Real.log (Real.Gamma (h+(a:ℝ))) =
      Real.log (h+(a:ℝ)-1)+Real.log (Real.Gamma (h+(a:ℝ)-1)) := by
    have heq : h+(a:ℝ) = (h+(a:ℝ)-1)+1 := by ring
    conv_lhs => rw [heq]
    rw [Real.Gamma_add_one hp.ne',Real.log_mul hp.ne' (Real.Gamma_pos_of_pos hp).ne']
  have hl : Real.log (h+(a:ℝ)-1) = Real.log h+Real.log (1+((a-1:ℚ):ℝ)/h) := by
    have ht : h+(a:ℝ)-1 = h*(1+((a-1:ℚ):ℝ)/h) := by push_cast; field_simp; ring
    have hlast : 0 < 1+((a-1:ℚ):ℝ)/h := by
      have heq : 1+((a-1:ℚ):ℝ)/h = (h+(a:ℝ)-1)/h := by push_cast; field_simp; ring
      rw [heq]
      exact div_pos hp hq
    rw [ht,Real.log_mul hq.ne' hlast.ne']
  dsimp [affineStirlingValue]
  rw [hg,hl]
  push_cast
  rw [show h+((a:ℝ)-1)=h+(a:ℝ)-1 by ring]
  ring

lemma affine_stirling_neg_nat_gevrey (m : ℕ) :
    Analysis.GevreyOneAsymptotic (affineStirlingValue (-(m:ℚ))) (affineStirlingSeries (-(m:ℚ))) := by
  induction m with
  | zero => simpa using affine_stirling_zero_gevrey
  | succ m ih =>
    convert affine_stirling_down_gevrey (-(m:ℚ)) ih using 1 <;> push_cast <;> ring

lemma affine_stirling_neg_half_gevrey :
    Analysis.GevreyOneAsymptotic (affineStirlingValue (-1/2)) (affineStirlingSeries (-1/2)) := by
  convert affine_stirling_down_gevrey (1/2) (affine_stirling_positive_gevrey (1/2) (by norm_num)) using 1 <;> norm_num

end WP.HigherOrder.V5
