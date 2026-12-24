import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourChainBorel
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.ContourSamples
import Papers.WP.Proof.Local.BallBorel.RoundedBallData
import Papers.WP.Proof.Geometry.CompactFiniteApproximation

/-! Borel compact GHP readout for the original marked duration-one code.
The finite approximations keep the actual contour metric, root and area. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory WP.V5.MeasuredGeometry
open scoped Topology ENNReal NNReal unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding WP.V5.Local.BallBorel

private abbrev Paths := LifetimeLabelPaths × I

/-- The compact carrier at its original natural contour probability. -/
def unitContourCarrier (p : LifetimeLabelPaths × I) : CompactPointedMeasured :=
  contourProbabilityCarrier p unitTimeProbability

private def contourSamples {n : ℕ} (centers : Fin (n+1) → I) (p : Paths) :
    Fin (n+2) → unitContourCarrier p :=
  fun i => unitContourProjection p.1 (Fin.cases p.2 centers i)

private theorem measurable_contour_sample_matrix {n : ℕ} (centers : Fin (n+1) → I)
    {ε : ℝ} (hε : 0 < ε) :
    Measurable (fun p : Paths => roundedDistanceMatrix (contourSamples centers p) ε hε) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have hTime (i : Fin (n+2)) : Measurable (fun p : Paths => (Fin.cases p.2 centers i : I)) := by
    refine Fin.cases (motive := fun i => Measurable (fun p : Paths => (Fin.cases p.2 centers i : I)))
      ?_ (fun _ => ?_) i
    · exact measurable_snd
    · exact measurable_const
  have hPair : Measurable (fun p : Paths =>
      ((p.1,Fin.cases p.2 centers i,Fin.cases p.2 centers j) : MarkedContourPaths 1)) :=
    measurable_fst.prodMk ((hTime i).prodMk (hTime j))
  let distance (q : MarkedContourPaths 1) : ℝ :=
    (chainEDistance (finiteTreeSame 1 q.1.1) (finiteCost 1 q.1.2) q.2.1 q.2.2).toReal
  have hBorel : Measurable distance :=
    ENNReal.measurable_toReal.comp (measurable_marked_contour_chainEDistance 1)
  have hRaw : Measurable (fun p : Paths =>
      distance (p.1,Fin.cases p.2 centers i,Fin.cases p.2 centers j)) := hBorel.comp hPair
  have hRound := (Nat.measurable_ceil.comp (hRaw.div_const ε)).add
    (measurable_const : Measurable (fun _ : Paths => if i = j then (0 : ℕ) else 1))
  exact hRound

private def sampleAssignment {n : ℕ} (assign : I → Fin (n+1)) : I → Fin (n+2) := Fin.succ ∘ assign

private def contourApproximation {n : ℕ} (centers : Fin (n+1) → I) (assign : I → Fin (n+1))
    (ε : ℝ) (hε : 0 < ε) (p : Paths × ProbabilityMeasure I) : CompactPointedMeasured :=
  let η := ε / ((n+2 : ℕ) : ℝ)
  finiteMeasuredBall (n+1) ε hε (roundedDistanceMatrix (contourSamples centers p.1) ε hε)
    (roundedWeights (p.2.toMeasure.map (sampleAssignment assign)) η) η

private theorem measurable_contour_approximation {n : ℕ} (centers : Fin (n+1) → I)
    (assign : I → Fin (n+1)) (hAssign : Measurable assign) {ε : ℝ} (hε : 0 < ε) :
    Measurable (fun p => toCompactGHP (contourApproximation centers assign ε hε p)) := by
  let η := ε / ((n+2 : ℕ) : ℝ)
  have hTag : Measurable (sampleAssignment assign) := (measurable_of_countable Fin.succ).comp hAssign
  have hMeasure : Measurable (fun p : Paths × ProbabilityMeasure I =>
      p.2.toMeasure.map (sampleAssignment assign)) := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp_rw [Measure.map_apply hTag hS]
    exact (Measure.measurable_coe (hTag hS)).comp (measurable_subtype_coe.comp measurable_snd)
  exact (measurable_finiteMeasuredBall (n+1) ε hε η).comp
    (((measurable_contour_sample_matrix centers hε).comp measurable_fst).prodMk
      (measurable_roundedWeights hMeasure η))

private theorem contour_approximation_le {n : ℕ} (centers : Fin (n+1) → I) (assign : I → Fin (n+1))
    (hAssign : Measurable assign) (p : Paths × ProbabilityMeasure I) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (hb : ε' ≤ ε)
    (hNear : ∀ t : I, dist ((unitContourProjection p.1.1 t : contourProbabilityCarrier p.1 p.2))
      (contourSamples centers p.1 (sampleAssignment assign t)) ≤ ε) :
    compactGHP (contourProbabilityCarrier p.1 p.2).toPointedMeasured
      (contourApproximation centers assign ε' hε' p).toPointedMeasured ≤ 5 * ε := by
  let X := contourProbabilityCarrier p.1 p.2
  let Y := contourApproximation centers assign ε' hε' p
  let u : I → X := unitContourProjection p.1.1
  let label : I → Fin (n+2) := sampleAssignment assign
  let f : Fin (n+2) → X := contourSamples centers p.1
  let g : Fin (n+2) → Y := id
  let ν := p.2.toMeasure.map label
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  let η := ε' / ((n+2 : ℕ) : ℝ)
  have hη : 0 < η := div_pos hε' (by positivity)
  have hTag : Measurable label := (measurable_of_countable Fin.succ).comp hAssign
  apply compactGHP_le_of_label_approximation X Y p.2.toMeasure u label f g 0 hε
    rfl rfl ?_ (finiteCodeProjection_surjective 1 p.1.1.1 p.1.1.2) Function.surjective_id hNear
    (continuous_unitContourProjection p.1.1).measurable hTag rfl ?_
  · intro i j
    exact (abs_dist_sub_roundedDistanceMatrix f ε' hε' i j).trans (by linarith)
  · intro S _
    change finiteWeightMeasure (roundedWeights ν η) η S ≤ ν S ∧
      ν S ≤ finiteWeightMeasure (roundedWeights ν η) η S + ENNReal.ofReal ε
    have hMass := roundedMeasure_comparison ν hη S
    have hBound : ((n+2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal η ≤ ENNReal.ofReal ε := by
      have hCast : ENNReal.ofReal (((n+2 : ℕ) : ℝ)) = ((n+2 : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.toReal_natCast (n+2), ENNReal.ofReal_toReal (by simp)]
      rw [← hCast, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hn : (((n+2 : ℕ) : ℝ)) ≠ 0 := by positivity
      dsimp only [η]
      rwa [mul_div_cancel₀ _ hn]
    exact ⟨hMass.1,hMass.2.trans (add_le_add le_rfl hBound)⟩

/-- Joint Borel readout for the whole original contour carrier, a marked
root time, and a varying probability measure on the contour. -/
theorem measurable_contourProbabilityCarrier :
    Measurable (fun p : Paths × ProbabilityMeasure I => toCompactGHP (contourProbabilityCarrier p.1 p.2)) := by
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose k centers assign _ hAssign hNear using fun n : ℕ => exists_borel_finite_net (0 : I) (hε n)
  let F n p := toCompactGHP (contourApproximation (centers n) (assign n) (ε n) (hε n) p)
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  apply measurable_of_tendsto_metrizable (f := F)
    (fun n => measurable_contour_approximation (centers n) (assign n) (hAssign n) (hε n))
  rw [tendsto_pi_nhds]
  intro p
  rw [Metric.tendsto_nhds]
  intro b hb
  let a := b / 10
  have ha : 0 < a := div_pos hb (by norm_num)
  let u : I → contourProbabilityCarrier p.1 p.2 := unitContourProjection p.1.1
  have hU : UniformContinuous u := CompactSpace.uniformContinuous_of_continuous
    (continuous_unitContourProjection p.1.1)
  obtain ⟨δ,hδ,hSmall⟩ := Metric.uniformContinuous_iff.mp hU a ha
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hε₀.eventually (gt_mem_nhds (lt_min ha hδ))] with n hn
  have hn' : ε n < min a δ := hn
  have hN (t : I) : dist (u t) (contourSamples (centers n) p.1 (sampleAssignment (assign n) t)) ≤ a := by
    change dist (u t) (u (centers n (assign n t))) ≤ a
    exact (hSmall ((hNear n t).trans (hn'.trans_le (min_le_right _ _)))).le
  have hCost := contour_approximation_le (centers n) (assign n) (hAssign n) p ha (hε n)
    (hn'.le.trans (min_le_left _ _)) hN
  change dist (toCompactGHP (contourApproximation (centers n) (assign n) (ε n) (hε n) p))
    (toCompactGHP (contourProbabilityCarrier p.1 p.2)) < b
  let Y := contourApproximation (centers n) (assign n) (ε n) (hε n) p
  have he : compactGHPDistance (toCompactGHP (contourProbabilityCarrier p.1 p.2)) (toCompactGHP Y) =
      compactGHP (contourProbabilityCarrier p.1 p.2).toPointedMeasured Y.toPointedMeasured :=
    CompactGHPQuotient.representative_inf_eq _ _
  change dist (toCompactGHP Y) (toCompactGHP (contourProbabilityCarrier p.1 p.2)) < b
  rw [dist_comm, CompactProper.compactClassMetric_dist, he]
  exact hCost.trans_lt (by dsimp [a]; linarith)

end WP.V5.Brownian.MeasuredReroot
