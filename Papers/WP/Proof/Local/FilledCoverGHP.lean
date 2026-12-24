import Papers.WP.Proof.Geometry.MeasuredGHPPolish.LimitMidpoints
import Papers.WP.Proof.Geometry.CompactGHPQuotient
import Papers.WP.Proof.Geometry.CompactProperEndpoint.MetricTopology
import Papers.WP.Proof.Local.FilledCoverCertificate

/-! A Borel observation of small energy on a fixed closed ball. The
finite cover may use centers outside this ball. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped ENNReal NNReal Topology
open WP.V5.MeasuredGeometry

namespace WP.V5.Spectral.PlanarCutoffs.SphereNet

/-- Pull the observed pairwise distances back without requiring that the
chosen approximate correspondence be measurable. -/
theorem pull_observed_distance (A Y : CompactPointedMeasured) {δ : ℝ}
    (hn : compactGHP A.toPointedMeasured Y.toPointedMeasured < δ) :
    ∃ j : Y → A, (∀ x, |dist x Y.root - dist (j x) A.root| ≤ 2 * δ) ∧
      ∀ x y, |dist x y - dist (j x) (j y)| ≤ 2 * δ := by
  obtain ⟨_, ⟨m, hm, rfl⟩, hCost⟩ :=
    (csInf_lt_iff (CompactMeasuredComparison.ghp_cost_set_bddBelow A Y)
      (CompactMeasuredComparison.ghp_cost_set_nonempty A Y)).mp hn
  let : MetricSpace (A ⊕ Y) := m
  let : TopologicalSpace (A ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : MeasurableSpace (A ⊕ Y) :=
    RadialClass.originalSumBorel A.toPointedMeasured Y.toPointedMeasured
  let l : A → A ⊕ Y := Sum.inl
  let u : Y → A ⊕ Y := Sum.inr
  obtain ⟨hl, hu⟩ := hm
  change Isometry l at hl
  change Isometry u at hu
  change dist (l A.root) (u Y.root) + hausdorffDist (range l) (range u) +
    levyProkhorovDist (A.measure.map l) (Y.measure.map u) < δ at hCost
  have hLP : 0 ≤ levyProkhorovDist (A.measure.map l) (Y.measure.map u) := ENNReal.toReal_nonneg
  have hRoot : dist (u Y.root) (l A.root) < δ := by
    rw [dist_comm]
    linarith [hausdorffDist_nonneg (s := range l) (t := range u)]
  have hH : hausdorffDist (range l) (range u) < δ := by
    linarith [dist_nonneg (x := l A.root) (y := u Y.root)]
  have hFin : hausdorffEDist (range l) (range u) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨_, A.root, rfl⟩ ⟨_, Y.root, rfl⟩
      (isCompact_range hl.continuous).isBounded (isCompact_range hu.continuous).isBounded
  have he (x : Y) : ∃ y : A, dist (u x) (l y) < δ := by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_dist_lt_of_hausdorffDist_lt' (mem_range_self x) hH hFin
    exact ⟨y,by simpa only [dist_comm] using hy⟩
  choose j hj using he
  have hDist (a b : Y) (a' b' : A) (ha : dist (u a) (l a') < δ)
      (hb : dist (u b) (l b') < δ) : |dist a b - dist a' b'| ≤ 2 * δ := by
    have h := dist_dist_dist_le (u a) (u b) (l a') (l b')
    rw [Real.dist_eq, hu.dist_eq, hl.dist_eq] at h
    linarith
  exact ⟨j, fun x => hDist x _ _ _ (hj x) hRoot, fun x y => hDist x y _ _ (hj x) (hj y)⟩

def certObservation (n : ℕ) (δ d R E : ℝ) : Set CompactGHP :=
  {v | ∃ X : CompactPointedMeasured, toCompactGHP X = v ∧
    ((fun x => dist x X.root),dist) ∈ CertSet X n δ d R E}

set_option maxHeartbeats 600000 in
-- The convergence concerns all pairs of points of an arbitrary compact representative.
theorem cert_of_mem_closure (Y : CompactPointedMeasured) {n : ℕ} {δ d R E : ℝ}
    (hy : toCompactGHP Y ∈ closure (certObservation n δ d R E)) :
    ((fun x => dist x Y.root),dist) ∈ CertSet Y n δ d R E := by
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  let ε (k : ℕ) := 1 / ((k : ℝ) + 1)
  have he (k : ℕ) : ∃ p : ObsData Y, p ∈ CertSet Y n δ d R E ∧
      (∀ x, dist (p.1 x) (dist x Y.root) ≤ 2 * ε k) ∧
      (∀ x y, dist (p.2 x y) (dist x y) ≤ 2 * ε k) := by
    obtain ⟨v,⟨A,rfl,ha⟩,hv⟩ := Metric.mem_closure_iff.mp hy (ε k) (by unfold ε; positivity)
    rw [dist_comm] at hv
    change compactGHPDistance (toCompactGHP A) (toCompactGHP Y) < ε k at hv
    have hdist : compactGHPDistance (toCompactGHP A) (toCompactGHP Y) =
        compactGHP A.toPointedMeasured Y.toPointedMeasured :=
      CompactGHPQuotient.representative_inf_eq A Y
    obtain ⟨j,hr,hxy⟩ := pull_observed_distance A Y (hdist ▸ hv : _ < ε k)
    refine ⟨_,pull_certSet ha j,?_,?_⟩
    · intro x
      rw [dist_comm,Real.dist_eq]
      exact hr x
    · intro x y
      rw [dist_comm,Real.dist_eq]
      exact hxy x y
  choose p hp hr hxy using he
  have hε : Tendsto (fun k => 2 * ε k) atTop (𝓝 0) := by
    simpa [ε] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine (isClosed_certSet n δ d R E).mem_of_tendsto (f := p) (b := atTop) ?_
    (Eventually.of_forall hp)
  apply Tendsto.prodMk_nhds
  · exact tendsto_pi_nhds.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun k => hr k x) hε)
  · exact tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y =>
      tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ => dist_nonneg) (fun k => hxy k x y) hε)

theorem isClosed_certObservation (n : ℕ) (δ d R E : ℝ) :
    IsClosed (certObservation n δ d R E) := by
  apply isClosed_of_closure_subset
  intro v hv
  obtain ⟨Y,rfl⟩ := Quot.exists_rep v
  exact ⟨Y,rfl,cert_of_mem_closure Y hv⟩

def goodBall (δ R E : ℝ) : Set CompactGHP :=
  ⋃ n : ℕ, ⋃ k : ℕ, certObservation n δ (δ - 1 / ((k : ℝ) + 1)) R E

theorem measurable_goodBall (δ R E : ℝ) : MeasurableSet (goodBall δ R E) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (isClosed_certObservation _ _ _ _ _).measurableSet

end WP.V5.Spectral.PlanarCutoffs.SphereNet
