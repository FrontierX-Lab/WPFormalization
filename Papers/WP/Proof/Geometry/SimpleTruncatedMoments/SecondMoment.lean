import Papers.WP.Proof.Geometry.SimpleTruncatedMoments.SquarePartition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators Topology
universe u v w z
namespace WP.V5.Stage1.SimpleTruncatedMoments
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Stage1.SimplePairs WP.V5.Stage1.SimpleFirstMean WP.Task2.CoefficientsWindows
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain) (MI : MirzakhaniIntegration G H T)

include B MI in
/-- True COMPLETE second moment of the actual simple curve sum. The four
original-pair integrals have independently proved limits/integrability;
no limiting moment is assumed. -/
theorem simple_second_moment_limit (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0≤L) (f : ℝ→ℝ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀t∈Icc (0 : ℝ) L,|f t|≤C) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),(simpleSum H X L f)^2
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)^2) atTop
      (𝓝 ((∫t in Icc 0 L,f t*t*WP.V5.Stage1.PositivePlanar.positivePlanarDensity P G lam t)^2)) := by
  have hC : 0≤C := (abs_nonneg (f 0)).trans (hbound 0 ⟨le_rfl,hL⟩)
  have hF : Measurable (fun x : Fin 2→ℝ => f (x 0)*f (x 1)) :=
    (hf.comp (measurable_pi_apply 0)).mul (hf.comp (measurable_pi_apply 1))
  have hb : ∀x : Fin 2→ℝ,(∀i,x i∈Icc (0 : ℝ) L) → |f (x 0)*f (x 1)|≤C*C := by
    intro x hx;rw [abs_mul]
    exact mul_le_mul (hbound _ (hx 0)) (hbound _ (hx 1)) (abs_nonneg _) hC
  have hd := diagonalWeightSum_second_scale_zero H T MI gs ns hg lam hlam hdensity L hL f f hf hf C C hbound hbound
  have hl := WP.V5.Stage1.TwoPlanarCaps.leading_product_moment_limit H T MI gs ns hg lam hlam hdensity L hL
    (fun _ => f) (fun _ => hf) (fun _ => C) (fun _ => hbound)
  have ho := WP.V5.Stage1.OtherDisjointPairs.weighted_second_scale_zero H T MI gs ns hg lam hlam hdensity L hL _ hF (C*C) hb
  have hi := WP.V5.Stage1.IntersectingPairs.weighted_second_scale_zero H T A AC B MI gs ns hg lam hlam hdensity L hL f f hf hf C C hbound hbound
  have ht := ((hd.add hl).add ho).add hi
  simp only [zero_add,add_zero,←pow_two] at ht
  apply ht.congr'
  filter_upwards [square_eventually_integrable_and_mean H T A AC B MI gs ns hg lam hlam hdensity L hL f hf C hbound] with j hj
  rw [hj.2]
  simp only [add_div]

include B MI in
/-- The actual original CLOSED[d,T] full-repetition statistic has its
second mean equal to the square of the SAME mu_s as the first mean. -/
theorem truncated_second_moment_limit (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (_heven : ∀x : ℝ,W (-x)=W x) (d Tmax : ℝ) (hd : 0<d) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),(statistic H W d Tmax X)^2
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)^2) atTop
      (𝓝 ((limitMean P G lam W d Tmax)^2)) := by
  by_cases hT : 0≤Tmax
  · obtain ⟨hf,C,_hC,hb⟩ := WP.V5.Stage1.PositivePlanar.Weighted.truncated_waist_test W hsmooth hsupport d Tmax hd
    have ht := simple_second_moment_limit H T A AC B MI gs ns hg lam hlam hdensity Tmax hT
      _ hf C hb
    rw [WP.V5.Stage1.TwoPlanarCaps.truncated_density_integral P G lam W d Tmax hd] at ht
    exact ht
  · have he : Icc d Tmax=∅ := Icc_eq_empty_of_lt ((lt_of_not_ge hT).trans hd)
    simp only [statistic,lengthTest,limitMean,he,Set.indicator_empty,simpleSum,Finset.sum_const_zero,
      zero_pow (by decide : 2≠0),integral_zero,zero_div,Measure.restrict_empty,integral_zero_measure,mul_zero]
    exact tendsto_const_nhds

include B MI in
lemma normalized_eventual_integrability (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (d Tmax : ℝ) (hd : 0<d) :
    ∀ᶠj in atTop,
      Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) => normalizedStatistic H W d Tmax X)
        (wpProbability G (gs j) (ns j)) ∧
      Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) => (normalizedStatistic H W d Tmax X)^2)
        (wpProbability G (gs j) (ns j)) := by
  by_cases hT : 0≤Tmax
  · obtain ⟨hf,C,_hC,hb⟩ := WP.V5.Stage1.PositivePlanar.Weighted.truncated_waist_test W hsmooth hsupport d Tmax hd
    obtain ⟨N,hN⟩ := simpleSum_integrable_and_mean H T MI
    filter_upwards [hg.eventually_ge_atTop N,
      square_eventually_integrable_and_mean H T A AC B MI gs ns hg lam hlam hdensity Tmax hT _ hf C hb] with j hj hsq
    constructor
    · exact (hN (gs j) hj (ns j) Tmax hT _ hf C hb).1.div_const _
    · have hi := hsq.1.div_const ((gs j : ℝ)^2)
      simpa only [normalizedStatistic,statistic,lengthTest,div_pow] using hi
  · have he : Icc d Tmax=∅ := Icc_eq_empty_of_lt ((lt_of_not_ge hT).trans hd)
    refine Eventually.of_forall fun j => ?_
    simp only [normalizedStatistic,statistic,lengthTest,he,Set.indicator_empty,simpleSum,Finset.sum_const_zero,
      zero_div,zero_pow (by decide : 2≠0)]
    constructor <;> constructor
    · exact aestronglyMeasurable_zero
    · simp [HasFiniteIntegral]
    · exact aestronglyMeasurable_zero
    · simp [HasFiniteIntegral]

end WP.V5.Stage1.SimpleTruncatedMoments
