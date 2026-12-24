import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingPrefixLaw
import Papers.WP.Proof.Spectral.CriticalMatching.ActualPointProcessMatching.SourceGap

/-! The physical spectral-gap CDF in (16.5), obtained from moving spectral
voids on the actual graph rather than a low-energy gap surrogate. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking WP.Probability
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.SharpCountMatching
open WP.V5.Stage1.CriticalActualGap WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.ActualSourceNoncompact
open scoped ENNReal NNReal _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc₀ : CompleteAmbient A} {B : SourceBundle A hc₀} {W : ClassicalWPSource B}

private theorem actual_moving_prefix_void_eq_gap_defect (hG : SourceGraphCertificates W)
    (Q : SpectralClassicalRegularity W hG) (n : ℕ → ℕ)
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g)) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ g in atTop, {X : G.Moduli g (n g) (fun _=>0) | movingSourcePrefixCount hG Q g (n g) a X = 0} =
      {X | (1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2 < a} := by
  filter_upwards [hPos,eventually_ge_atTop (2:ℕ)] with g hPos hg
  have ht : 1/4-a*(cuspScale g (n g))^2 < (1/4:ℝ) := sub_lt_self _ (mul_pos ha (sq_pos_of_pos hPos))
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  have hn : 0 < n g := by
    by_contra! h
    have he : n g = 0 := by omega
    simp only [cuspScale,he,Nat.cast_zero,zero_div,lt_irrefl] at hPos
  ext X
  simp only [mem_ofPred_eq,movingSourcePrefixCount,dite_eq_left ht]
  rw [← sourceActualPoint_prefix W hG Q g (n g) _ ht X]
  have hCount := PointMeasure.count_spec ActualOperator.LowEnergy (sourceActualPoint W hG Q g (n g) X)
    (ModelGap.lowPrefixWindow (1/4-a*(cuspScale g (n g))^2) ht)
  have hZero : (sourceActualPoint W hG Q g (n g) X).count ActualOperator.LowEnergy
      (ModelGap.lowPrefixWindow (1/4-a*(cuspScale g (n g))^2) ht) = 0 ↔
      (sourceActualPoint W hG Q g (n g) X).toMeasure {e | e.val ≤ 1/4-a*(cuspScale g (n g))^2} = 0 := by
    change _ ↔ (sourceActualPoint W hG Q g (n g) X).toMeasure (ModelGap.lowPrefixWindow _ ht).carrier = 0
    rw [hCount]
    simp only [Nat.cast_eq_zero]
  rw [hZero,← ModelGap.firstGap_gt_iff_prefix_void (sourceActualPoint W hG Q g (n g) X) _ ht]
  have hGap : firstGap (sourceActualPoint W hG Q g (n g) X) = sourceActualGap W hG g (n g) X := by
    rw [sourceActualPoint_of_stable W hG Q g (n g) hs,sourceActualGap,dite_eq_left hs]
    exact firstGap_actual_measure (sourceLift W g (n g) hs X).group (hG g (n g) hs X)
      (Q.lowCounting g (n g) hs X) (actual_source_cusp_not_compact W g (n g) hs X hn)
  rw [hGap,div_lt_iff₀ (sq_pos_of_pos hPos)]
  constructor <;> intro h <;> linarith

/-- On the original spectrum the void is precisely the event that
the physical gap deficit is strictly below the test threshold. -/
theorem actual_moving_prefix_void_event_eq_gap_defect
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG) (n : ℕ → ℕ)
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g)) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ g in atTop, {X : G.Moduli g (n g) (fun _=>0) | movingSourcePrefixCount hG Q g (n g) a X = 0} =
      {X | (1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2 < a} :=
  actual_moving_prefix_void_eq_gap_defect hG Q n hPos a ha

/-- Strict void limits at every positive threshold imply the closed
Fréchet CDF at the same positive thresholds. -/
theorem wp_moving_actual_gap_frechet_cdf_of_voids
    (hG : SourceGraphCertificates W) (n : ℕ → ℕ)
    (hVoid : ∀ x > 0, Tendsto (fun g => (wpProbability G g (n g)).real
      {X | (1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2 < x})
      atTop (𝓝 (Real.exp (-edgeIntensityConstant/x)))) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun g => (wpProbability G g (n g)).real
      {X | (1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2 ≤ a})
      atTop (𝓝 (Real.exp (-edgeIntensityConstant/a))) := by
  let μ (g : ℕ) := wpProbability G g (n g)
  let F (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) :=
    (1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2
  let f (x : ℝ) := Real.exp (-edgeIntensityConstant/x)
  have hCT : ContinuousAt f a := by
    unfold f
    apply Real.continuous_exp.continuousAt.comp
    exact continuousAt_const.div continuousAt_id ha.ne'
  change Tendsto (fun g => (μ g).real {X | F g X ≤ a}) atTop (𝓝 (f a))
  apply tendsto_order.mpr
  constructor
  · intro z hz
    filter_upwards [(hVoid a ha).eventually (lt_mem_nhds hz)] with g hg
    let _ : IsFiniteMeasure (μ g) := WP.RandomGeometry.wpProbability_isFinite G g (n g)
    exact hg.trans_le (measureReal_mono (fun X (h : F g X < a) => show F g X ≤ a from h.le))
  · intro z hz
    have hNear : ∀ᶠ x : ℝ in 𝓝[>] a, a < x ∧ f x < z :=
      (show ∀ᶠ x : ℝ in 𝓝[>] a, a < x from self_mem_nhdsWithin).and
        ((hCT.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hz))
    obtain ⟨b,hab,hbz⟩ := hNear.exists
    have hb := ha.trans hab
    filter_upwards [(hVoid b hb).eventually (gt_mem_nhds hbz)] with g hg
    let _ : IsFiniteMeasure (μ g) := WP.RandomGeometry.wpProbability_isFinite G g (n g)
    exact (measureReal_mono (fun X (h : F g X ≤ a) => show F g X < b from h.trans_lt hab)).trans_lt hg

/-- The positive-argument CDF formula (16.5) on the original uncapped gap.
The explicit prior probabilistic inputs are the scalar moving model law and
the corresponding matching conclusions at every positive threshold. -/
theorem wp_moving_actual_gap_frechet_cdf_of_model_law
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG) (n : ℕ → ℕ)
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hModel : ∀ a > 0, LawConverges (fun g => wpProbability G g (n g))
      (fun g X (_ : Fin 1) => pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2))
      (productPoissonMeasure (fun _ => Real.toNNReal (edgeIntensityConstant/a))) (fun z => z))
    (hMatch : ∀ a > 0, Tendsto (fun g => (wpProbability G g (n g)).real {X |
      movingSourcePrefixCount hG Q g (n g) a X ≠ pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2)})
      atTop (𝓝 0)) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun g => (wpProbability G g (n g)).real
      {X | (1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2 ≤ a})
      atTop (𝓝 (Real.exp (-edgeIntensityConstant/a))) := by
  let μ (g : ℕ) := wpProbability G g (n g)
  apply wp_moving_actual_gap_frechet_cdf_of_voids hG n ?_ a ha
  intro x hx
  apply (wp_moving_spectral_void_probability_of_model_law hG Q n hPos x hx
    (hModel x hx) (hMatch x hx)).congr'
  filter_upwards [actual_moving_prefix_void_eq_gap_defect hG Q n hPos x hx] with g hg
  exact congrArg (fun s => (μ g).real s) hg

end WP.V5.Stage1.LiteralCutTransplant
