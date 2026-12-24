import Papers.WP.Proof.Geometry.OtherDisjointPairRemainder.Limit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators Topology
universe u v w z
namespace WP.V5.Stage1.OtherDisjointPairs
open Set Filter MeasureTheory WP.External
open WP.V5.Stage1.SimplePairs WP.V5.Stage1.SimpleFirstMean WP.Task2.CoefficientsWindows
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include MI in
/-- SOURCE appN413–419: the COMPLETE original non-leading disjoint simple
ordered-pair statistic, with FULL repetitions in BOTH CLOSED[d,T] slots,
has a genuine absolute O(g) mean and derived integrability. -/
theorem truncated_remaining_linear_bound (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (_heven : ∀x : ℝ,W (-x)=W x) (d Tmax : ℝ) (hd : 0<d) :
    ∃M : ℝ,0<M ∧ ∀ᶠj in atTop,
      Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
        weightedSum H T X Tmax (fun R =>
          (Icc d Tmax).indicator (simpleWaistWeight W) (R 0)*
            (Icc d Tmax).indicator (simpleWaistWeight W) (R 1))) (wpProbability G (gs j) (ns j)) ∧
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
        |weightedSum H T X Tmax (fun R =>
          (Icc d Tmax).indicator (simpleWaistWeight W) (R 0)*
            (Icc d Tmax).indicator (simpleWaistWeight W) (R 1))|
        ∂wpProbability G (gs j) (ns j))≤M*(gs j : ℝ) := by
  by_cases hT : 0≤Tmax
  · obtain ⟨hf,C,hC,hbound⟩ := WP.V5.Stage1.PositivePlanar.Weighted.truncated_waist_test W hsmooth hsupport d Tmax hd
    exact weighted_linear_bound H T MI gs ns hg lam hlam hdensity Tmax hT (fun R =>
      (Icc d Tmax).indicator (simpleWaistWeight W) (R 0)*
        (Icc d Tmax).indicator (simpleWaistWeight W) (R 1))
      ((hf.comp (measurable_pi_apply 0)).mul (hf.comp (measurable_pi_apply 1))) (C*C) (by
        intro x hx
        rw [abs_mul]
        exact mul_le_mul (hbound _ (hx 0)) (hbound _ (hx 1)) (abs_nonneg _) (by positivity))
  · have he : Icc d Tmax=∅ := Icc_eq_empty_of_lt ((lt_of_not_ge hT).trans hd)
    refine ⟨1,by norm_num,Eventually.of_forall fun j => ?_⟩
    constructor
    · simp only [he,Set.indicator_empty,mul_zero,weightedSum,selectedSum,
        ite_self,Finset.sum_const_zero]
      constructor
      · exact aestronglyMeasurable_zero
      · simp [HasFiniteIntegral]
    · simp only [he,Set.indicator_empty,mul_zero,weightedSum,selectedSum,
        ite_self,Finset.sum_const_zero,abs_zero,integral_zero,one_mul]
      exact Nat.cast_nonneg _

include MI in
/-- Genuine full remaining-disjoint-pair SECOND-MOMENT remainder at g² scale.
Original endpoints, full repetition weights and arbitrary finite prefixes
are retained; no remaining-pair moment was an interface field. -/
theorem truncated_remaining_absolute_second_scale_zero (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (_heven : ∀x : ℝ,W (-x)=W x) (d Tmax : ℝ) (hd : 0<d) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
        |weightedSum H T X Tmax (fun R =>
          (Icc d Tmax).indicator (simpleWaistWeight W) (R 0)*
            (Icc d Tmax).indicator (simpleWaistWeight W) (R 1))|
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)^2) atTop (𝓝 0) := by
  by_cases hT : 0≤Tmax
  · obtain ⟨hf,C,hC,hbound⟩ := WP.V5.Stage1.PositivePlanar.Weighted.truncated_waist_test W hsmooth hsupport d Tmax hd
    exact weighted_absolute_second_scale_zero H T MI gs ns hg lam hlam hdensity Tmax hT (fun R =>
      (Icc d Tmax).indicator (simpleWaistWeight W) (R 0)*
        (Icc d Tmax).indicator (simpleWaistWeight W) (R 1))
      ((hf.comp (measurable_pi_apply 0)).mul (hf.comp (measurable_pi_apply 1))) (C*C) (by
        intro x hx
        rw [abs_mul]
        exact mul_le_mul (hbound _ (hx 0)) (hbound _ (hx 1)) (abs_nonneg _) (by positivity))
  · have he : Icc d Tmax=∅ := Icc_eq_empty_of_lt ((lt_of_not_ge hT).trans hd)
    simp only [he,Set.indicator_empty,mul_zero,weightedSum,selectedSum,ite_self,
      Finset.sum_const_zero,abs_zero,integral_zero,zero_div]
    exact tendsto_const_nhds

include MI in
theorem truncated_remaining_second_scale_zero (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (_heven : ∀x : ℝ,W (-x)=W x) (d Tmax : ℝ) (hd : 0<d) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
        weightedSum H T X Tmax (fun R =>
          (Icc d Tmax).indicator (simpleWaistWeight W) (R 0)*
            (Icc d Tmax).indicator (simpleWaistWeight W) (R 1))
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)^2) atTop (𝓝 0) := by
  by_cases hT : 0≤Tmax
  · obtain ⟨hf,C,hC,hbound⟩ := WP.V5.Stage1.PositivePlanar.Weighted.truncated_waist_test W hsmooth hsupport d Tmax hd
    exact weighted_second_scale_zero H T MI gs ns hg lam hlam hdensity Tmax hT (fun R =>
      (Icc d Tmax).indicator (simpleWaistWeight W) (R 0)*
        (Icc d Tmax).indicator (simpleWaistWeight W) (R 1))
      ((hf.comp (measurable_pi_apply 0)).mul (hf.comp (measurable_pi_apply 1))) (C*C) (by
        intro x hx
        rw [abs_mul]
        exact mul_le_mul (hbound _ (hx 0)) (hbound _ (hx 1)) (abs_nonneg _) (by positivity))
  · have he : Icc d Tmax=∅ := Icc_eq_empty_of_lt ((lt_of_not_ge hT).trans hd)
    simp only [he,Set.indicator_empty,mul_zero,weightedSum,selectedSum,ite_self,
      Finset.sum_const_zero,integral_zero,zero_div]
    exact tendsto_const_nhds

end WP.V5.Stage1.OtherDisjointPairs
