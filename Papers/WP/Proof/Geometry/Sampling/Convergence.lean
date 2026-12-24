import Papers.WP.Proof.Geometry.Sampling.Control
import Papers.WP.Proof.Geometry.Sampling.Forward
import Papers.WP.Proof.Geometry.CompleteFinitePointedGP

/-! The exact equivalence of the marked sample law and pointed GP topologies. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace WP.V5.MeasuredGeometry.Sampling

theorem gp_cost {X Y : PolishPointedProbability} {k : ℕ} {p : Fin k → X} {q : Fin k → Y}
    {r : ℝ} (hr : 0 < r) {K : Set X} (hK : MeasurableSet K) (ht : X.measure.real Kᶜ ≤ r)
    (hoc : ∀ x ∈ K, ∃ i, dist (p i) x < r)
    (hm : ∀ s, mass X p r s ≤ mass Y q r s + r)
    (hd : dist (matrix Y.root k q) (matrix X.root k p) < r) :
    compactGP X.toPointedMeasured Y.toPointedMeasured ≤ 5 * r := by
  have hdist : dist (finiteSampleMatrix X k p) (finiteSampleMatrix Y k q) ≤ 2 * r := by
    rw [dist_comm]
    exact hd.le.trans (by linarith)
  obtain ⟨m,hm',hroot,ha⟩ := couple_centers X Y p q hr hdist
  have hu : compactGP X.toPointedMeasured Y.toPointedMeasured ≤
      commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured m := by
    apply csInf_le _ (show commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured m ∈
      {δ : ℝ | ∃ t : MetricSpace (X ⊕ Y),
        CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured t ∧
          δ = commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured t} from ⟨m,hm',rfl⟩)
    refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    unfold commonAmbientGPCost
    exact add_nonneg dist_nonneg ENNReal.toReal_nonneg
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : UniformSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace (X ⊕ Y) := @borel _ instTopologicalSpaceSum
  have : BorelSpace (X ⊕ Y) :=
    ⟨congrArg (fun t => @borel (X ⊕ Y) t)
      (compatible_complete_sum_topology X.toPointedMeasured Y.toPointedMeasured m hm').symm⟩
  have hl : Isometry (Sum.inl : X → X ⊕ Y) := hm'.1
  have hh : Isometry (Sum.inr : Y → X ⊕ Y) := hm'.2
  have hpro := control_distance hr hK ht hoc hm hl hh ha
  exact hu.trans ((add_le_add hroot.le hpro).trans (by linarith))

theorem gp_and_weak (Xn : ℕ → PolishPointedProbability) (X : PolishPointedProbability) :
    Tendsto (fun n => compactGP (Xn n).toPointedMeasured X.toPointedMeasured)
      atTop (𝓝 0) ↔ SampleWeak Xn X := by
  refine ⟨gp_implies_weak Xn X, fun h => tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro t ht
    apply Eventually.of_forall
    intro i
    refine ht.trans_le (le_csInf
      ⟨_, Metric.metricSpaceSum, ⟨Metric.isometry_inl, Metric.isometry_inr⟩, rfl⟩ ?_)
    rintro _ ⟨m, _, rfl⟩
    unfold commonAmbientGPCost
    exact add_nonneg dist_nonneg ENNReal.toReal_nonneg
  intro ε he
  let r := min (ε / 6) (1 / 2)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨k,p,K,hp,hK,ht,hoc⟩ := centers X hr
  have hr' : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  filter_upwards [match_centers h p hp hr hr'] with n hn
  obtain ⟨q,hd,hm⟩ := hn
  rw [complete_finite_pointed_gp_symm (Xn n).toPointedMeasured X.toPointedMeasured]
  exact (gp_cost hr hK ht hoc hm hd).trans_lt (by
    have hle : r ≤ ε / 6 := min_le_left _ _
    linarith)

end WP.V5.MeasuredGeometry.Sampling
