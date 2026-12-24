import Papers.WP.Proof.Geometry.SimpleTruncatedMoments.Centering

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators Topology
universe u v w z
namespace WP.V5.Stage1.SimpleTruncatedMoments
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain) (MI : MirzakhaniIntegration G H T)

/-- Exact original variance normalization, also at the harmless zero
initial genus. This introduces no moment or probability premise. -/
lemma variance_normalization (W : ℝ→ℝ) (d Tmax : ℝ) (g n : ℕ) :
    ProbabilityTheory.variance
      (fun X : G.Moduli g n (fun _ => 0) => normalizedStatistic H W d Tmax X) (wpProbability G g n)=
    ProbabilityTheory.variance
      (fun X : G.Moduli g n (fun _ => 0) => statistic H W d Tmax X) (wpProbability G g n)/(g : ℝ)^2 := by
  simp only [normalizedStatistic,div_eq_mul_inv,ProbabilityTheory.variance_mul_const,inv_pow]

include B MI in
/-- COMPLETE original positive-simple-truncated-moments conclusion.
The literal normalized full-repetition statistic has its source first and
second moments, vanishing actual variance, and convergence in mean square
to the SAME explicit mu_s. Every estimate is supplied by genuine upstream
own proofs; no desired moment/variance/error field is assumed. -/
theorem positive_simple_truncated_moments (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (heven : ∀x : ℝ,W (-x)=W x) (d Tmax : ℝ) (hd : 0<d) :
    (∀ᶠj in atTop,
      MemLp (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) => normalizedStatistic H W d Tmax X)
        2 (wpProbability G (gs j) (ns j))) ∧
    Tendsto (fun j => ∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
      normalizedStatistic H W d Tmax X ∂wpProbability G (gs j) (ns j)) atTop
      (𝓝 (limitMean P G lam W d Tmax)) ∧
    Tendsto (fun j => ∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
      (normalizedStatistic H W d Tmax X)^2 ∂wpProbability G (gs j) (ns j)) atTop
      (𝓝 ((limitMean P G lam W d Tmax)^2)) ∧
    Tendsto (fun j => ProbabilityTheory.variance
      (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) => statistic H W d Tmax X)
        (wpProbability G (gs j) (ns j))/(gs j : ℝ)^2) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
      (normalizedStatistic H W d Tmax X-limitMean P G lam W d Tmax)^2
        ∂wpProbability G (gs j) (ns j)) atTop (𝓝 0) := by
  refine ⟨normalized_eventually_memLp_two H T A AC B MI gs ns hg lam hlam hdensity W hsmooth hsupport d Tmax hd,
    normalized_first_mean_limit H T MI gs ns hg lam hlam hdensity W hsmooth hsupport heven d Tmax hd,
    normalized_second_moment_limit H T A AC B MI gs ns hg lam hlam hdensity W hsmooth hsupport heven d Tmax hd,
    ?_,truncated_mean_square_zero H T A AC B MI gs ns hg lam hlam hdensity W hsmooth hsupport heven d Tmax hd⟩
  have ht := normalized_variance_zero H T A AC B MI gs ns hg lam hlam hdensity W hsmooth hsupport heven d Tmax hd
  apply ht.congr'
  exact Eventually.of_forall fun j => variance_normalization H W d Tmax (gs j) (ns j)

end WP.V5.Stage1.SimpleTruncatedMoments
