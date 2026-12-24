import Papers.WP.Proof.Spectral.Supercritical.ActualRates.AllTypeScoreLaw
import Papers.WP.Proof.Probability.PointMeasureDilationConvergence
import Papers.WP.Proof.Probability.PoissonProcessExistence

/-! Replacing the limiting multiplier by the actual moving M₂ in (17.1). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z

namespace WP.V5.Stage1.SupercriticalPlanarScore
open WP WP.External WP.Probability WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseCapCount
open Filter Set MeasureTheory
open scoped ENNReal NNReal BigOperators _root_.Topology

private def scoreMultiplier (P : PsiTheory) (x : ℝ) : PositiveScale :=
  let a := Real.toNNReal (Real.sqrt (areaMoment P 2 x))
  if h : 0 < a then ⟨a,h⟩ else ⟨1,by norm_num⟩

private lemma scoreMultiplier_coe (P : PsiTheory) (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    ((scoreMultiplier P x).val : ℝ) = Real.sqrt (areaMoment P 2 x) := by
  have hp : 0 < Real.sqrt (areaMoment P 2 x) :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (areaMoment_two_ge_one P x hx))
  unfold scoreMultiplier
  rw [dite_eq_left (Real.toNNReal_pos.mpr hp)]
  exact Real.coe_toNNReal _ hp.le

private lemma primitiveSaddle_mem_Ico (g n : ℕ) (hg : 1 ≤ g) :
    primitiveSaddleX g n ∈ Ico (0 : ℝ) xCritical := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hd : 0 ≤ 2*((n-1:ℕ):ℝ)/(2*(g:ℝ)-1) := div_nonneg (by positivity) (by linarith)
  have hy := (Analysis.densityY_spec _ hd).1
  exact ⟨XR_nonneg_interior _ hy,XR_strictMonoOn hy.2.le (by simp) hy.2⟩

private lemma planarDensitySaddle_mem_Ico (l : ℝ≥0∞) (hl : l ≠ ∞) :
    planarDensitySaddle l ∈ Ico (0 : ℝ) xCritical := by
  rw [planar_density_saddle_finite l hl]
  have hy := (Analysis.densityY_spec l.toReal ENNReal.toReal_nonneg).1
  exact ⟨XR_nonneg_interior _ hy,XR_strictMonoOn hy.2.le (by simp) hy.2⟩

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)

/-- The all-type score process in the actual moving units of (17.1). -/
def originalSupercriticalScorePoint {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) :
    PointMeasure ℝ≥0 :=
  allTypeScorePoint H X (scoreMultiplier P (primitiveSaddleX g n))

/-- On the genuine source window the normalized score prefix counts the
physical waists at the exact `A_g / (2π²)` length scale. -/
theorem originalSupercriticalScorePoint_prefix {g n : ℕ}
    (hg : 1 ≤ g) (hn : 2 ≤ n) (X : G.Moduli g n (fun _ => 0)) (t : ℝ≥0) :
    (originalSupercriticalScorePoint H X).count ℝ≥0 (nnrealPrefixWindow t) =
    ∑ j ∈ Finset.range (n-1), H.planarCount X (j+2)
      ((t:ℝ)*((j:ℝ)+1)/(supercriticalScale P g n/physicalP)) := by
  unfold originalSupercriticalScorePoint allTypeScorePoint
  rw [finiteTypeScorePoint_prefix, scoreMultiplier_coe P _ (primitiveSaddle_mem_Ico g n hg)]
  have hP : physicalP ≠ 0 := by unfold physicalP; positivity
  have hp := pantsScale_positive g n hg hn
  rw [supercriticalScale,mul_div_cancel_left₀ _ hP,Real.sqrt_mul hp.le,pantsLengthScale,ite_eq_left hp]
  apply Finset.sum_congr rfl
  intro j _
  rw [div_div, mul_comm (Real.sqrt (areaMoment P 2 (primitiveSaddleX g n)))]

include T C MI in
/-- In each convergent bounded-density regime, the whole genuine physical
score process converges to PPP(2t dt) in the moving original normalization. -/
theorem original_supercritical_score_poisson_at_density (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g : ℝ) ≤ M*g)
    (l : ℝ≥0∞) (hlf : l ≠ ∞)
    (hl : Tendsto (fun g : ℕ => ENNReal.ofReal ((n g : ℝ)/g)) atTop (𝓝 l))
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0)) (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q) :
    LawConverges (fun g => wpProbability G g (n g)) (fun _g X => originalSupercriticalScorePoint H X) Q id := by
  let s := scoreMultiplier P (planarDensitySaddle l)
  let sg (g : ℕ) := scoreMultiplier P (primitiveSaddleX g (n g))
  let A (g : ℕ) : PositiveScale := ⟨(sg g).val/s.val,div_pos (sg g).property s.property⟩
  let μ g := wpProbability G g (n g)
  have hx := planarDensitySaddle_mem_Ico l hlf
  have hNorm : (s.val:ℝ)^2 = areaMoment P 2 (planarDensitySaddle l) := by
    rw [scoreMultiplier_coe P _ hx, Real.sq_sqrt (zero_le_one.trans (areaMoment_two_ge_one P _ hx))]
  have hFixed := original_all_type_score_poisson_fixed H T C MI n hn M hM hDensity l hlf hl s hNorm Q hQ
  have hxg : ∀ᶠ g in atTop, primitiveSaddleX g (n g) ∈ Ico 0 xCritical :=
    (eventually_ge_atTop (1:ℕ)).mono (fun g hg => primitiveSaddle_mem_Ico g (n g) hg)
  have hlim := primitive_saddle_tendsto_density_fast n hn l hl
  have hm : Tendsto (fun g => areaMoment P 2 (primitiveSaddleX g (n g))) atTop
      (𝓝 (areaMoment P 2 (planarDensitySaddle l))) :=
    ((super_moment_identity P).2.1 _ hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim,hxg⟩)
  have hsg : Tendsto (fun g => ((sg g).val:ℝ)) atTop (𝓝 (s.val:ℝ)) := by
    rw [scoreMultiplier_coe P _ hx]
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp hm).congr'
      (hxg.mono (fun g h => (scoreMultiplier_coe P _ h).symm))
  have hA : Tendsto (fun g => ((A g).val:ℝ)) atTop (𝓝 1) := by
    have hs : 0 < (s.val:ℝ) := by exact_mod_cast s.property
    simpa only [A,NNReal.coe_div,div_self hs.ne'] using hsg.div_const (s.val:ℝ)
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((pants_fast_cusps_tendsto_atTop n hn).eventually_ge_atTop 1)
  have hScaleBad : ∀ δ > (0:ℝ),
      Tendsto (fun g => (μ g) {X : G.Moduli g (n g) (fun _ => 0) | δ ≤ |((A g).val:ℝ)-1|})
        atTop (𝓝 0) := by
    intro δ hδ
    apply tendsto_const_nhds.congr'
    have habs := (hA.sub_const 1).abs
    rw [sub_self,abs_zero] at habs
    filter_upwards [habs.eventually (eventually_lt_nhds hδ)] with g hg
    rw [show {X : G.Moduli g (n g) (fun _ => 0) | δ ≤ |((A g).val:ℝ)-1|} = ∅ by
      ext X
      simp [not_le_of_gt hg],measure_empty]
  have hDil := lawConverges_pointMeasureDilation μ
    (fun _g X => allTypeScorePoint H X s) (fun g _ => A g) Q id hprob
    (Eventually.of_forall (fun g => finiteTypeScorePoint_aemeasurable H s (n g-1) (μ g)))
    (Eventually.of_forall (fun _ => measurable_const.aemeasurable)) measurable_id.aemeasurable hFixed hScaleBad
  have heq (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) :
      pointMeasureDilation (A g) (allTypeScorePoint H X s) = originalSupercriticalScorePoint H X := by
    unfold allTypeScorePoint originalSupercriticalScorePoint
    rw [finiteTypeScorePoint_dilation]
    have he : (⟨(A g).val*s.val,mul_pos (A g).property s.property⟩ : PositiveScale) = sg g := by
      apply Subtype.ext
      exact div_mul_cancel₀ _ s.property.ne'
    rw [he]
    rfl
  simpa only [heq] using hDil

end WP.V5.Stage1.SupercriticalPlanarScore
