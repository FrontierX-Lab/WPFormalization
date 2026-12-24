import Papers.WP.Proof.Geometry.SimpleTruncatedMoments.SecondMoment
import Mathlib.Probability.Moments.Variance

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators Topology
universe u v w z
namespace WP.V5.Stage1.SimpleTruncatedMoments
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint

/-- Ordinary integral algebra with all required integrability proved at
its actual consumer. No asymptotic moment is an input to this identity. -/
lemma centered_square_integrable_and_integral {alpha : Type*} [MeasurableSpace alpha]
    (mu : Measure alpha) [IsProbabilityMeasure mu] (f : alpha→ℝ) (a : ℝ)
    (hf : Integrable f mu) (hf2 : Integrable (fun x => (f x)^2) mu) :
    Integrable (fun x => (f x-a)^2) mu ∧
      (∫x,(f x-a)^2 ∂mu)=(∫x,(f x)^2 ∂mu)-2*a*(∫x,f x ∂mu)+a^2 := by
  have he : (fun x => (f x-a)^2)=fun x => (f x)^2-2*a*f x+a^2 := by funext x;ring
  constructor
  · rw [he]
    exact (hf2.sub (hf.const_mul (2*a))).add (integrable_const (a^2))
  · have hsub := integral_sub hf2 (hf.const_mul (2*a))
    have hadd := integral_add (hf2.sub (hf.const_mul (2*a))) (integrable_const (a^2))
    simp only [Pi.sub_apply] at hsub hadd
    rw [he,hadd,hsub,integral_const_mul]
    simp

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain) (MI : MirzakhaniIntegration G H T)

include T MI in
theorem normalized_first_mean_limit (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (heven : ∀x : ℝ,W (-x)=W x) (d Tmax : ℝ) (hd : 0<d) :
    Tendsto (fun j => ∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
      normalizedStatistic H W d Tmax X ∂wpProbability G (gs j) (ns j)) atTop
      (𝓝 (limitMean P G lam W d Tmax)) := by
  simp only [normalizedStatistic,integral_div]
  exact WP.V5.Stage1.SimpleFirstMean.all_simple_truncated_waist_first_mean H T MI gs ns hg lam hlam hdensity
    W hsmooth hsupport heven d Tmax hd

include B MI in
theorem normalized_second_moment_limit (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (heven : ∀x : ℝ,W (-x)=W x) (d Tmax : ℝ) (hd : 0<d) :
    Tendsto (fun j => ∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
      (normalizedStatistic H W d Tmax X)^2 ∂wpProbability G (gs j) (ns j)) atTop
      (𝓝 ((limitMean P G lam W d Tmax)^2)) := by
  simp only [normalizedStatistic,div_pow,integral_div]
  exact truncated_second_moment_limit H T A AC B MI gs ns hg lam hlam hdensity W hsmooth hsupport heven d Tmax hd

/-- Positive finite total volume, and hence the probability law, follow
INTERNALLY from positive density. No all-index stable assumption is used. -/
lemma eventual_wp_probability (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam)) :
    ∀ᶠj in atTop,IsProbabilityMeasure (wpProbability G (gs j) (ns j)) := by
  have hn := WP.V5.Stage1.LeadingLimit.cusps_tendsto_of_positive_density gs ns hg lam hlam hdensity
  filter_upwards [hg.eventually_ge_atTop 3,hn.eventually_ge_atTop 1] with j hgj hnj
  exact WP.V5.CoefficientsVolume.actual_wp_probability P G (gs j) (ns j) (by unfold WP.Stable;omega) hnj

include B MI in
lemma normalized_eventually_memLp_two (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (d Tmax : ℝ) (hd : 0<d) :
    ∀ᶠj in atTop,MemLp (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) => normalizedStatistic H W d Tmax X)
      2 (wpProbability G (gs j) (ns j)) := by
  filter_upwards [normalized_eventual_integrability H T A AC B MI gs ns hg lam hlam hdensity W hsmooth hsupport d Tmax hd] with j hj
  exact (memLp_two_iff_integrable_sq hj.1.aestronglyMeasurable).mpr hj.2

include B MI in
/-- Actual variance tends to zero, from the proved first and second
moments and internally derived L²/probability facts. -/
theorem normalized_variance_zero (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (heven : ∀x : ℝ,W (-x)=W x) (d Tmax : ℝ) (hd : 0<d) :
    Tendsto (fun j => ProbabilityTheory.variance
      (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) => normalizedStatistic H W d Tmax X)
        (wpProbability G (gs j) (ns j))) atTop (𝓝 0) := by
  have h1 := normalized_first_mean_limit H T MI gs ns hg lam hlam hdensity W hsmooth hsupport heven d Tmax hd
  have h2 := normalized_second_moment_limit H T A AC B MI gs ns hg lam hlam hdensity W hsmooth hsupport heven d Tmax hd
  have ht := h2.sub (h1.pow 2)
  simp only [sub_self] at ht
  apply ht.congr'
  filter_upwards [eventual_wp_probability (G:=G) gs ns hg lam hlam hdensity,
    normalized_eventually_memLp_two H T A AC B MI gs ns hg lam hlam hdensity W hsmooth hsupport d Tmax hd] with j hprob hmem
  let := hprob
  exact (ProbabilityTheory.variance_eq_sub hmem).symm

include B MI in
/-- The original actual normalized truncated simple statistic converges
in MEAN SQUARE to the SAME explicit mu_s. W may have either sign. -/
theorem truncated_mean_square_zero (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (heven : ∀x : ℝ,W (-x)=W x) (d Tmax : ℝ) (hd : 0<d) :
    Tendsto (fun j => ∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
      (normalizedStatistic H W d Tmax X-limitMean P G lam W d Tmax)^2
        ∂wpProbability G (gs j) (ns j)) atTop (𝓝 0) := by
  let a := limitMean P G lam W d Tmax
  have h1 := normalized_first_mean_limit H T MI gs ns hg lam hlam hdensity W hsmooth hsupport heven d Tmax hd
  have h2 := normalized_second_moment_limit H T A AC B MI gs ns hg lam hlam hdensity W hsmooth hsupport heven d Tmax hd
  have ht := (h2.sub (tendsto_const_nhds.mul h1 : Tendsto
    (fun j => (2*a)*(∫X : G.Moduli (gs j) (ns j) (fun _ => 0),normalizedStatistic H W d Tmax X
      ∂wpProbability G (gs j) (ns j))) atTop (𝓝 ((2*a)*a)))).add_const (a^2)
  have hz : a^2-(2*a)*a+a^2=0 := by ring
  change Tendsto _ _ (𝓝 (a^2-2*a*a+a^2)) at ht
  rw [hz] at ht
  apply ht.congr'
  filter_upwards [eventual_wp_probability (G:=G) gs ns hg lam hlam hdensity,
    normalized_eventual_integrability H T A AC B MI gs ns hg lam hlam hdensity W hsmooth hsupport d Tmax hd] with j hprob hint
  let := hprob
  exact (centered_square_integrable_and_integral _ _ a hint.1 hint.2).2.symm

end WP.V5.Stage1.SimpleTruncatedMoments
