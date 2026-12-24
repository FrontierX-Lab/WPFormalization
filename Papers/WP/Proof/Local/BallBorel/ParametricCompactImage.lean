import Papers.WP.Proof.Local.BallBorel.RoundedBallData
import Papers.WP.Proof.Geometry.CompactFiniteApproximation
import Papers.WP.Proof.Geometry.CompactProperEndpoint.MetricTopology
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Borel passage from marked compact images of a fixed compact carrier.
The pointwise moduli need not be uniform across the source family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology

namespace WP.V5.Local.BallBorel
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper

/-- The original compact GHP class of a family of continuous compact images
is measurable from the pairwise distances and the upstairs measure. -/
theorem measurable_compactImageGHP {A K : Type} [MeasurableSpace A]
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (root : K) (X : A → CompactPointedMeasured) (p : ∀ a, K → X a)
    (hp : ∀ a, Continuous (p a)) (hSurj : ∀ a, Function.Surjective (p a))
    (hRoot : ∀ a, p a root = (X a).root)
    (μ : A → Measure K) (hμ : Measurable μ) (hFinite : ∀ a, IsFiniteMeasure (μ a))
    (hMass : ∀ a, (μ a).map (p a) = (X a).measure)
    (hDistance : ∀ z w : K, Measurable (fun a => dist (p a z) (p a w))) :
    Measurable (fun a => toCompactGHP (X a)) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hLim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose N centers assign hZero hAssign hNear using fun n : ℕ => exists_borel_finite_net root (hε n)
  let η (n : ℕ) := ε n / ((N n+1 : ℕ) : ℝ)
  let f (n : ℕ) (a : A) (i : Fin (N n+1)) := p a (centers n i)
  let ν (n : ℕ) (a : A) := (μ a).map (assign n)
  let d (n : ℕ) (a : A) := roundedDistanceMatrix (f n a) (ε n) (hε n)
  let w (n : ℕ) (a : A) := roundedWeights (ν n a) (η n)
  let Y (n : ℕ) (a : A) := finiteMeasuredBall (N n) (ε n) (hε n) (d n a) (w n a) (η n)
  let F (n : ℕ) (a : A) := toCompactGHP (Y n a)
  have hF (n : ℕ) : Measurable (F n) := by
    have hd : Measurable (d n) := by
      apply Measurable.subtype_mk
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      exact (Nat.ceil_mono.measurable.comp
        ((hDistance (centers n i) (centers n j)).div_const (ε n))).add
          (measurable_const (a := if i = j then 0 else 1))
    have hν : Measurable (ν n) := by
      apply Measure.measurable_of_measurable_coe
      intro s hs
      simp_rw [ν,Measure.map_apply (hAssign n) hs]
      exact (Measure.measurable_coe (hAssign n hs)).comp hμ
    exact (measurable_finiteMeasuredBall (N n) (ε n) (hε n) (η n)).comp
      (hd.prodMk (measurable_roundedWeights hν (η n)))
  let : MetricSpace CompactGHP := compactClassMetric
  apply measurable_of_tendsto_metrizable (f := F) hF
  rw [tendsto_pi_nhds]
  intro a
  apply Metric.tendsto_nhds.mpr
  intro t ht
  let u := p a
  have hUnif : UniformContinuous u :=
    uniformContinuousOn_univ.mp (isCompact_univ.uniformContinuousOn_of_continuous (hp a).continuousOn)
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuous_iff.mp hUnif (t/6) (by positivity)
  have hEventually : ∀ᶠ n in atTop, ε n < min δ (t/6) :=
    hLim.eventually (gt_mem_nhds (lt_min hδ (by positivity)))
  filter_upwards [hEventually] with n hn
  let : IsFiniteMeasure (μ a) := hFinite a
  rw [dist_comm,compactClassMetric_dist]
  change compactGHPDistance (toCompactGHP (X a)) (toCompactGHP (Y n a)) < t
  have hBridge : compactGHPDistance (toCompactGHP (X a)) (toCompactGHP (Y n a)) =
      compactGHP (X a).toPointedMeasured (Y n a).toPointedMeasured :=
    CompactGHPQuotient.representative_inf_eq (X a) (Y n a)
  rw [hBridge]
  apply lt_of_le_of_lt ?_ (show 5*(t/6) < t by linarith)
  let g : Fin (N n+1) → Y n a := id
  refine compactGHP_le_of_label_approximation (X a) (Y n a) (μ a)
    u (assign n) (f n a) g 0 (by positivity) ?_ rfl ?_ (hSurj a)
    Function.surjective_id ?_ (hp a).measurable (hAssign n) (hMass a) ?_
  · change p a (centers n 0) = (X a).root
    rw [hZero n,hRoot a]
  · intro i j
    exact (abs_dist_sub_roundedDistanceMatrix (f n a) (ε n) (hε n) i j).trans
      (by linarith [(lt_min_iff.mp hn).2])
  · intro z
    exact (hU ((hNear n z).trans ((lt_min_iff.mp hn).1))).le
  · intro s _
    change finiteWeightMeasure (w n a) (η n) s ≤ ν n a s ∧
      ν n a s ≤ finiteWeightMeasure (w n a) (η n) s + ENNReal.ofReal (t/6)
    obtain ⟨h₁,h₂⟩ := roundedMeasure_comparison_totalMesh (ν n a) (hε n) s
    exact ⟨h₁,h₂.trans (add_le_add (le_refl _) (ENNReal.ofReal_le_ofReal (lt_min_iff.mp hn).2.le))⟩

end WP.V5.Local.BallBorel
