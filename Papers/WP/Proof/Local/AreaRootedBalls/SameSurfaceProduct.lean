import Papers.WP.Proof.Local.SpatialBallObservables.Mean
import Papers.WP.Proof.Local.Targets.LocalFamilyTargets
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! Sampling two independent physical area roots after a single WP draw. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

universe v w
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
namespace WP.V5.Local.SpatialBall
open WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.MeasuredGeometry
open WP.External WP.External.HyperbolicPacking

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A}

section Sampling

variable (B : SourceBundle A hc) (C : QuotientClassicalGeometry)
  (g n : ℕ) (hs : WP.Stable g n) (r s : ℝ≥0)

/-- Sample X once under normalized WP measure, then draw the two area roots
independently conditional on X and forget X. The radii may differ. -/
def wpSameSurfaceBallPairLaw : Measure (CompactGHP × CompactGHP) :=
  (wpProbability G g n).bind
    ((sourceBallKernel B C g n hs r).prod (sourceBallKernel B C g n hs s))

/-- The conditional ball kernel is the image of the product of the two
normalized physical area laws on the original surface X. -/
theorem source_ball_pair_kernel_eq_area (X : G.Moduli g n (fun _ => 0)) :
    ((sourceBallKernel B C g n hs r).prod (sourceBallKernel B C g n hs s)) X =
      ((B.sourceAreaRootLaw g n X).prod (B.sourceAreaRootLaw g n X)).map
        (Prod.map (sourcePointBall B C g n hs X r) (sourcePointBall B C g n hs X s)) := by
  rw [Kernel.prod_apply]
  change (sourceBallLaw B C g n hs X r).prod (sourceBallLaw B C g n hs X s) = _
  have hArea := B.areaCompatibility g n hs X
  change MeasurePreserving (B.pointIsometry g n hs X) _ _ at hArea
  have : IsProbabilityMeasure (B.sourceAreaRootLaw g n X) :=
    (Measure.isProbabilityMeasure_map_iff hArea.measurable.aemeasurable).mp (by
      rw [B.sourceAreaRootLaw_map g n hs X]
      exact WP.V5.Local.Representation.areaRootLaw_isProbability (B.cofiniteGroup g n hs X))
  exact Measure.map_prod_map _ _ (sourcePointBall_measurable B C g n hs X r)
    (sourcePointBall_measurable B C g n hs X s)

/-- Mixed expectation for the actual single-surface, two-area-root sampling
is the WP integral of the product of the two original spatial averages. -/
theorem wp_same_surface_ball_pair_integral
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0)
    (f q : CompactGHP → ℝ) (hf : Measurable f) (hq : Measurable q)
    (K J : ℝ) (hK : 0 ≤ K) (hfK : ∀ b, |f b| ≤ K) (hqJ : ∀ b, |q b| ≤ J) :
    (∫ b, f b.1 * q b.2 ∂wpSameSurfaceBallPairLaw B C g n hs r s) =
      ∫ X, spatialAverage B C g n hs X r f * spatialAverage B C g n hs X s q
        ∂wpProbability G g n := by
  let := wpProbability_isProbabilityMeasure G g n hs hpos
  rw [wpSameSurfaceBallPairLaw, integral_probability_bind _ _
    (fun b : CompactGHP × CompactGHP => f b.1 * q b.2)
    ((hf.comp measurable_fst).mul (hq.comp measurable_snd)) (K * J)
    (fun b => by rw [abs_mul]; exact mul_le_mul (hfK _) (hqJ _) (abs_nonneg _) hK)]
  apply integral_congr_ae
  filter_upwards with X
  rw [Kernel.prod_apply]
  change (∫ b, f b.1 * q b.2 ∂(sourceBallKernel B C g n hs r X).prod
    (sourceBallKernel B C g n hs s X)) = _
  rw [integral_prod_mul, spatialAverage_eq_ball_integral B C g n hs X r f hf,
    spatialAverage_eq_ball_integral B C g n hs X s q hq]
  rfl

end Sampling

/-- Equations (20.1) and (20.2) imply the mixed product-test limit for
independent area roots on one WP surface. The constants are read from the
same unframed limit law at the two radii. -/
theorem wp_same_surface_ball_pair_limit
    (B : SourceBundle A hc) (C : QuotientClassicalGeometry)
    (lam : ℝ) (L : Measure (HyperbolicClass C))
    (hA : AnnealedAt B C lam L) (hQ : QuenchedAt B C lam L)
    (gs ns : ℕ → ℕ) (hs : ∀ k, WP.Stable (gs k) (ns k))
    (hpos : ∀ k, G.wpMeasure (gs k) (ns k) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun k => cuspDensity (gs k) (ns k)) atTop (𝓝 lam))
    (r s : ℝ≥0) (f q : CompactGHP → ℝ) (hf : Measurable f) (hq : Measurable q)
    (hfB : ∃ K : ℝ, ∀ b, |f b| ≤ K) (hqB : ∃ J : ℝ, ∀ b, |q b| ≤ J) :
    Tendsto (fun k => ∫ b, f b.1 * q b.2
        ∂wpSameSurfaceBallPairLaw B C (gs k) (ns k) (hs k) r s)
      atTop (𝓝 ((∫ x, f (hyperbolicBall C x r) ∂L) *
        ∫ x, q (hyperbolicBall C x s) ∂L)) := by
  obtain ⟨K, hK⟩ := hfB
  obtain ⟨J, hJ⟩ := hqB
  let (k : ℕ) := wpProbability_isProbabilityMeasure G (gs k) (ns k) (hs k) (hpos k)
  let : IsProbabilityMeasure L := hA.1
  let μ k := wpProbability G (gs k) (ns k)
  let a k := fun X => spatialAverage B C (gs k) (ns k) (hs k) X r f
  let b k := fun X => spatialAverage B C (gs k) (ns k) (hs k) X s q
  let c := ∫ x, f (hyperbolicBall C x r) ∂L
  let d := ∫ x, q (hyperbolicBall C x s) ∂L
  have hK₀ : 0 ≤ |K| := abs_nonneg K
  have hJ₀ : 0 ≤ |J| := abs_nonneg J
  have hK' (x) : |f x| ≤ |K| := (hK x).trans (le_abs_self K)
  have hJ' (x) : |q x| ≤ |J| := (hJ x).trans (le_abs_self J)
  obtain ⟨hfLp, hf2⟩ := hQ gs ns hs hpos hg hd r f hf ⟨K,hK⟩
  obtain ⟨hqLp, hq2⟩ := hQ gs ns hs hpos hg hd s q hq ⟨J,hJ⟩
  have hf1 : Tendsto (fun k => ∫ X, a k X ∂μ k) atTop (𝓝 c) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun k => by simpa only [Real.norm_eq_abs] using
        wp_mean_error_to_hyperbolic_law B C _ _ (hs k) r (hpos k) L f hf |K| hK₀ hK')
      (by simpa only [mul_zero] using (hA.2 gs ns hs hpos hg hd r).const_mul (2 * |K|))
  have hq1 : Tendsto (fun k => ∫ X, b k X ∂μ k) atTop (𝓝 d) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun k => by simpa only [Real.norm_eq_abs] using
        wp_mean_error_to_hyperbolic_law B C _ _ (hs k) s (hpos k) L q hq |J| hJ₀ hJ')
      (by simpa only [mul_zero] using (hA.2 gs ns hs hpos hg hd s).const_mul (2 * |J|))
  have hp (k : ℕ) : Integrable (fun X => (a k X-c) * (b k X-d)) (μ k) :=
    (hfLp k).integrable_mul (hqLp k)
  have hcov : Tendsto (fun k => ∫ X, (a k X-c) * (b k X-d) ∂μ k) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero (g := fun k =>
      ((∫ X, (a k X-c)^2 ∂μ k) + ∫ X, (b k X-d)^2 ∂μ k) / 2)
      (fun _ => norm_nonneg _) (fun k => ?_) ?_
    · calc
        _ ≤ ∫ X, |(a k X-c) * (b k X-d)| ∂μ k :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ X, ((a k X-c)^2 + (b k X-d)^2) / 2 ∂μ k := by
          apply integral_mono (hp k).abs (((hfLp k).integrable_sq.add (hqLp k).integrable_sq).div_const _)
          intro X
          change |(a k X-c) * (b k X-d)| ≤ ((a k X-c)^2 + (b k X-d)^2) / 2
          exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a k X-c + (b k X-d))],
            by nlinarith [sq_nonneg (a k X-c - (b k X-d))]⟩
        _ = ((∫ X, (a k X-c)^2 ∂μ k) + ∫ X, (b k X-d)^2 ∂μ k) / 2 := by
          rw [integral_div, integral_add (hfLp k).integrable_sq (hqLp k).integrable_sq]
    · simpa only [zero_add, zero_div] using (hf2.add hq2).div_const (2 : ℝ)
  have hsplit (k : ℕ) :
      (∫ X, a k X * b k X ∂μ k) = (∫ X, (a k X-c) * (b k X-d) ∂μ k) +
        d * (∫ X, a k X ∂μ k) + c * (∫ X, b k X ∂μ k) - c*d := by
    have ha : Integrable (a k) (μ k) :=
      Integrable.of_bound (measurable_spatialAverage B C _ _ (hs k) r f hf).aestronglyMeasurable |K|
        (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using
          (abs_spatialAverage_le B C _ _ (hs k) X r f hf |K| hK'))
    have hb : Integrable (b k) (μ k) :=
      Integrable.of_bound (measurable_spatialAverage B C _ _ (hs k) s q hq).aestronglyMeasurable |J|
        (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using
          (abs_spatialAverage_le B C _ _ (hs k) X s q hq |J| hJ'))
    calc
      _ = ∫ X, (a k X-c)*(b k X-d) + d*a k X + c*b k X - c*d ∂μ k := by
        apply integral_congr_ae
        exact ae_of_all _ fun X => by ring
      _ = _ := by
        have hsum : Integrable (fun X => (a k X-c)*(b k X-d) + d*a k X) (μ k) :=
          (hp k).add (ha.const_mul d)
        have hsum' : Integrable (fun X => (a k X-c)*(b k X-d) + d*a k X + c*b k X) (μ k) :=
          hsum.add (hb.const_mul c)
        rw [integral_sub hsum' (integrable_const _), integral_add hsum (hb.const_mul c),
          integral_add (hp k) (ha.const_mul d), integral_const_mul, integral_const_mul, integral_const]
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  simp_rw [wp_same_surface_ball_pair_integral B C _ _ _ _ _ (hpos _) f q hf hq
    |K| |J| hK₀ hK' hJ']
  change Tendsto (fun k => ∫ X, a k X * b k X ∂μ k) atTop (𝓝 (c*d))
  simp_rw [hsplit]
  convert (((hcov.add (hf1.const_mul d)).add (hq1.const_mul c)).sub_const (c*d)) using 2
  ring

end WP.V5.Local.SpatialBall
