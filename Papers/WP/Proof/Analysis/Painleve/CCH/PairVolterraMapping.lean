import Papers.WP.Proof.Analysis.Painleve.CCH.PairVolterraAnalytic
import Papers.WP.Proof.Analysis.Painleve.Borel.DiskAlgebra

/-! The literal pair map preserves the actual complete disk algebra. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory Filter
open scoped Topology

lemma pair_denominator_ne_zero {ρ : ℝ} (hρ1 : ρ ≤ 1) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) ρ) : (2 : ℂ) - z ≠ 0 := by
  intro he
  have hz2 : z = 2 := (sub_eq_zero.mp he).symm
  subst z
  have hz' : (2 : ℝ) ≤ ρ := by simpa only [mem_closedBall, dist_zero_right, Complex.norm_two] using hz
  linarith

lemma pair_inverse_denominator_continuousOn {ρ : ℝ} (hρ1 : ρ ≤ 1) :
    ContinuousOn (fun z : ℂ => (2 - z)⁻¹) (closedBall (0 : ℂ) ρ) :=
  (continuous_const.sub continuous_id).continuousOn.inv₀ (fun _ hz => pair_denominator_ne_zero hρ1 hz)

lemma pair_inverse_denominator_analyticOnNhd {ρ : ℝ} (hρ1 : ρ ≤ 1) :
    AnalyticOnNhd ℂ (fun z : ℂ => (2 - z)⁻¹) (ball (0 : ℂ) ρ) := by
  intro z hz
  exact (analyticAt_const.sub analyticAt_id).inv (pair_denominator_ne_zero hρ1 (ball_subset_closedBall hz))

lemma pairAInput_continuousOn {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {k A : ℂ → ℂ} (hk : ContinuousOn k (closedBall (0 : ℂ) (2 * ρ)))
    (hA : ContinuousOn A (closedBall (0 : ℂ) ρ)) :
    ContinuousOn (pairAInput k A) (closedBall (0 : ℂ) ρ) := by
  exact (pair_inverse_denominator_continuousOn hρ1).neg.mul
    ((hA.div_const 2).add (pairKernelAverage_continuousOn hρ hk Real.continuous_sqrt.continuousOn hA))

lemma pairAInput_analyticOnNhd {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {k A : ℂ → ℂ} (hk : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * ρ)))
    (hA : AnalyticOnNhd ℂ A (ball (0 : ℂ) ρ)) :
    AnalyticOnNhd ℂ (pairAInput k A) (ball (0 : ℂ) ρ) := by
  exact (pair_inverse_denominator_analyticOnNhd hρ1).neg.mul
    ((hA.div_const (c := 2)).add (pairKernelAverage_analyticOnNhd hρ hk Real.continuous_sqrt.continuousOn hA))

lemma pairBInput_continuousOn {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {k F A B : ℂ → ℂ} (hk : ContinuousOn k (closedBall (0 : ℂ) (2 * ρ)))
    (hF : ContinuousOn F (closedBall (0 : ℂ) ρ))
    (hA : ContinuousOn A (closedBall (0 : ℂ) ρ)) (hB : ContinuousOn B (closedBall (0 : ℂ) ρ)) :
    ContinuousOn (pairBInput ρ k F A B) (closedBall (0 : ℂ) ρ) := by
  have hi := pair_inverse_denominator_continuousOn hρ1
  exact (hi.mul hF).add (hi.mul ((((continuousOn_id.div_const 2).neg.mul hB).sub
    (continuousOn_id.mul (pairKernelAverage_continuousOn hρ hk continuousOn_const hB))).add
      (pairAnchorAverage_continuousOn hρ hk hA hB)))

lemma pairBInput_analyticOnNhd {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {k F A B : ℂ → ℂ} (hk : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * ρ)))
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) ρ))
    (hAc : ContinuousOn A (closedBall (0 : ℂ) ρ)) (hBc : ContinuousOn B (closedBall (0 : ℂ) ρ))
    (hB : AnalyticOnNhd ℂ B (ball (0 : ℂ) ρ)) :
    AnalyticOnNhd ℂ (pairBInput ρ k F A B) (ball (0 : ℂ) ρ) := by
  have hi := pair_inverse_denominator_analyticOnNhd hρ1
  exact (hi.mul hF).add (hi.mul ((((analyticOnNhd_id.div_const (c := (2 : ℂ))).neg.mul hB).sub
    (analyticOnNhd_id.mul (pairKernelAverage_analyticOnNhd hρ hk continuousOn_const hB))).add
      (pairAnchorAverage_analyticOnNhd hρ.le hk hAc hBc)))

lemma pairNextB_continuousOn {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {k F A B : ℂ → ℂ} (hk : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * ρ)))
    (hFc : ContinuousOn F (closedBall (0 : ℂ) ρ)) (hFa : AnalyticOnNhd ℂ F (ball (0 : ℂ) ρ))
    (hAc : ContinuousOn A (closedBall (0 : ℂ) ρ)) (hBc : ContinuousOn B (closedBall (0 : ℂ) ρ))
    (hBa : AnalyticOnNhd ℂ B (ball (0 : ℂ) ρ)) :
    ContinuousOn (pairNextB ρ k F A B) (closedBall (0 : ℂ) ρ) :=
  halfEulerInverse_continuousOn_closedBall hρ (pairBInput_continuousOn hρ.le hρ1 hk.continuousOn hFc hAc hBc)
    (pairBInput_analyticOnNhd hρ hρ1 hk hFa hAc hBc hBa)

lemma pairNextB_analyticOnNhd {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {k F A B : ℂ → ℂ} (hk : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * ρ)))
    (hFa : AnalyticOnNhd ℂ F (ball (0 : ℂ) ρ))
    (hAc : ContinuousOn A (closedBall (0 : ℂ) ρ)) (hBc : ContinuousOn B (closedBall (0 : ℂ) ρ))
    (hBa : AnalyticOnNhd ℂ B (ball (0 : ℂ) ρ)) :
    AnalyticOnNhd ℂ (pairNextB ρ k F A B) (ball (0 : ℂ) ρ) :=
  halfEulerInverse_analytic isOpen_ball (convex_ball _ _) (by simpa using hρ)
    (pairBInput_analyticOnNhd hρ hρ1 hk hFa hAc hBc hBa)

lemma complexSegmentIntegral_zero_eq_kernelAverage (f : ℂ → ℂ) (z : ℂ) :
    complexSegmentIntegral f 0 z = z * pairKernelAverage (fun _ => 1) (fun _ => 1) f z := by
  simp only [complexSegmentIntegral, pairKernelAverage, sub_zero, zero_add, Complex.ofReal_one, one_mul]

lemma complexSegmentIntegral_zero_continuousOn {ρ : ℝ} (hρ : 0 ≤ ρ)
    {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall (0 : ℂ) ρ)) :
    ContinuousOn (complexSegmentIntegral f 0) (closedBall (0 : ℂ) ρ) := by
  have he : complexSegmentIntegral f 0 = (fun z => z * pairKernelAverage (fun _ => 1) (fun _ => 1) f z) :=
    funext (complexSegmentIntegral_zero_eq_kernelAverage f)
  rw [he]
  exact continuousOn_id.mul (pairKernelAverage_continuousOn hρ continuousOn_const continuousOn_const hf)

lemma complexSegmentIntegral_zero_analyticOnNhd {ρ : ℝ} (hρ : 0 < ρ)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) ρ)) :
    AnalyticOnNhd ℂ (complexSegmentIntegral f 0) (ball (0 : ℂ) ρ) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro z hz
  exact (complexSegmentIntegral_hasDerivAt isOpen_ball
    ((convex_ball _ _).starConvex (by simpa using hρ)) hf hz).differentiableAt.differentiableWithinAt

lemma pairNextA_continuousOn {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {k F A B : ℂ → ℂ} (hk : ContinuousOn k (closedBall (0 : ℂ) (2 * ρ)))
    (hAc : ContinuousOn A (closedBall (0 : ℂ) ρ)) (qρ : ℂ) :
    ContinuousOn (pairNextA ρ k F A B qρ) (closedBall (0 : ℂ) ρ) := by
  exact (continuousOn_const.add (complexSegmentIntegral_zero_continuousOn hρ
    (pairAInput_continuousOn hρ hρ1 hk hAc))).sub continuousOn_const

lemma pairNextA_analyticOnNhd {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {k F A B : ℂ → ℂ} (hk : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * ρ)))
    (hAa : AnalyticOnNhd ℂ A (ball (0 : ℂ) ρ)) (qρ : ℂ) :
    AnalyticOnNhd ℂ (pairNextA ρ k F A B qρ) (ball (0 : ℂ) ρ) := by
  exact (analyticOnNhd_const.add (complexSegmentIntegral_zero_analyticOnNhd hρ
    (pairAInput_analyticOnNhd hρ hρ1 hk hAa))).sub analyticOnNhd_const

/-- Packaging a proved continuous, interior-analytic actual function introduces
no mathematical assumption beyond those two already proved properties. -/
def diskAlgebraOfFunction {ρ : ℝ} (f : ℂ → ℂ)
    (hc : ContinuousOn f (closedBall (0 : ℂ) ρ)) (ha : AnalyticOnNhd ℂ f (ball (0 : ℂ) ρ)) : DiskAlgebra ρ := by
  let c : C(closedBall (0 : ℂ) ρ, ℂ) := ⟨fun z => f z, hc.domRestrict⟩
  refine ⟨c, ?_⟩
  intro p hp
  apply (ha p hp).congr
  filter_upwards [isOpen_ball.mem_nhds hp] with z hz
  have hc' := extendValue_coe c ⟨z, ball_subset_closedBall hz⟩
  exact hc'.symm

@[simp] lemma diskAlgebraOfFunction_apply {ρ : ℝ} (f : ℂ → ℂ)
    (hc : ContinuousOn f (closedBall (0 : ℂ) ρ)) (ha : AnalyticOnNhd ℂ f (ball (0 : ℂ) ρ))
    (z : closedBall (0 : ℂ) ρ) : (diskAlgebraOfFunction f hc ha).val z = f z := rfl

end WP.Analysis.PainleveBorel
