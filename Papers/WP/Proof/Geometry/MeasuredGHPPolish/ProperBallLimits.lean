import Papers.WP.Proof.Geometry.MeasuredGHPPolish.ClosedBallChain
import Papers.WP.Proof.Geometry.MeasuredGHPPolish.GoodRadii
import Papers.WP.Proof.Geometry.ProperMeasuredTruncation.Truncation

/-! Almost-everywhere compact measured limits are compatible on good
interior radii and determine a proper measured local-GHP limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace WP.V5.MeasuredGeometry.PolishConstruction

open CompactProper CompactGlobal ProperTruncation

private theorem compact_class_tendsto_iff (X : ℕ → CompactPointedMeasured)
    (Y : CompactPointedMeasured) :
    Tendsto (fun n => toCompactGHP (X n)) atTop (𝓝 (toCompactGHP Y)) ↔
      Tendsto (fun n => compactGHP (X n).toPointedMeasured Y.toPointedMeasured) atTop (𝓝 0) := by
  let : MetricSpace CompactGHP := compactClassMetric
  rw [tendsto_iff_dist_tendsto_zero]
  have hDist (n : ℕ) : dist (toCompactGHP (X n)) (toCompactGHP Y) =
      compactGHP (X n).toPointedMeasured Y.toPointedMeasured :=
    CompactGHPQuotient.representative_inf_eq (X n) Y
  simp only [hDist]

private theorem truncation_class (X : ProperPointedMeasured) (r R : ℝ≥0) (hr : r ≤ R) :
    toCompactGHP ((X.closedBall R).toProper.closedBall r) = toCompactGHP (X.closedBall r) :=
  Quot.sound (ProperZero.measured_symm
    (nested_closedBall_measured_isometry X.toPointedMeasured r R hr))

private theorem good_radius_limit (X : ℕ → ProperPointedMeasured)
    (Y : CompactPointedMeasured) (r R : ℝ≥0) (hr : 0 < r) (hrR : r ≤ R)
    (hDense : closedBall Y.root (r : ℝ) ⊆ closure (ball Y.root (r : ℝ)))
    (hNull : NullRadialBoundary Y.toPointedMeasured r)
    (hY : Tendsto (fun n => compactGHP ((X n).closedBall R).toPointedMeasured Y.toPointedMeasured)
      atTop (𝓝 0)) :
    Tendsto (fun n => toCompactGHP ((X n).closedBall r)) atTop
      (𝓝 (toCompactGHP (Y.toProper.closedBall r))) := by
  have h := compact_ball_restriction_of_inward_density (fun n => (X n).closedBall R)
    Y r hr hDense hNull hY
  exact ((compact_class_tendsto_iff (fun n => ((X n).closedBall R).toProper.closedBall r)
    (Y.toProper.closedBall r)).mpr h).congr (fun n => truncation_class (X n) r R hrR)

private theorem rootedMeasuredIsometry_of_compact_class_eq {Y Z : CompactPointedMeasured}
    (h : toCompactGHP Y = toCompactGHP Z) :
    RootedMeasuredIsometry Y.toPointedMeasured Z.toPointedMeasured := by
  apply (compact_ghp_eq_zero_iff Y Z).mp
  let : MetricSpace CompactGHP := compactClassMetric
  calc
    compactGHP Y.toPointedMeasured Z.toPointedMeasured =
        dist (toCompactGHP Y) (toCompactGHP Z) :=
      (CompactGHPQuotient.representative_inf_eq Y Z).symm
    _ = 0 := by rw [h, dist_self]

/-- A controlled local-GHP Cauchy sequence has a proper measured limit.
The compact outer limits and interior identifications remain available
for proving an additional length property. -/
theorem exists_proper_limit_of_controlled_cauchy (X : ℕ → ProperPointedMeasured)
    (hX : ∀ n, localGHP (X n) (X (n + 1)) ≤ (1 / 2 : ℝ) ^ n) :
    ∃ (P : ProperPointedMeasured) (Y : ℕ → CompactPointedMeasured) (R r : ℕ → ℝ≥0),
      Tendsto (fun n => (r n : ℝ)) atTop atTop ∧ (∀ k, r k ≤ R k) ∧
      (∀ k, Tendsto (fun n => compactGHP ((X n).closedBall (R k)).toPointedMeasured
        (Y k).toPointedMeasured) atTop (𝓝 0)) ∧
      (∀ k, RootedMeasuredIsometry ((Y k).toProper.closedBall (r k)).toPointedMeasured
        (P.closedBall (r k)).toPointedMeasured) ∧
      Tendsto (fun n => localGHP (X n) P) atTop (𝓝 0) := by
  let : MetricSpace CompactGHP := compactClassMetric
  let : CompleteSpace CompactGHP := compactGHP_complete
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hC := ae_closedBall_cauchy X hX
  have hOuter (k : ℕ) : ∃ R : ℝ≥0, (k : ℝ) + 2 < R ∧
      CauchySeq (fun n => toCompactGHP ((X n).closedBall R)) := by
    obtain ⟨ρ, hρ, hρC⟩ := exists_good_radius_in_interval hC
      ((k : ℝ) + 2) ((k : ℝ) + 3) (by positivity) (by linarith)
    have hp : 0 ≤ ρ := (show 0 ≤ (k : ℝ) + 2 by positivity).trans hρ.1.le
    exact ⟨ρ.toNNReal, by simpa only [Real.coe_toNNReal ρ hp] using hρ.1, hρC⟩
  choose R hR hCauchy using hOuter
  have hCompactLimits (k : ℕ) : ∃ Y : CompactPointedMeasured,
      Tendsto (fun n => compactGHP ((X n).closedBall (R k)).toPointedMeasured
        Y.toPointedMeasured) atTop (𝓝 0) := by
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hCauchy k)
    obtain ⟨Y, hY⟩ := Quot.exists_rep y
    exact ⟨Y, (compact_class_tendsto_iff (fun n => (X n).closedBall (R k)) Y).mp
      ((show toCompactGHP Y = y from hY) ▸ hy)⟩
  choose Y hY using hCompactLimits
  have hGood : ∀ᵐ s : ℝ ∂μ, ∀ k,
      closedBall (Y k).root s ⊆ closure (ball (Y k).root s) ∧
        (Y k).measure (sphere (Y k).root s) = 0 := by
    apply ae_all_iff.mpr
    intro k
    obtain ⟨E, hE, hControl⟩ := countable_bad_compact_radii (Y k)
    have hAE : ∀ᵐ s : ℝ ∂μ, s ∉ E := by
      apply ae_iff.mpr
      simpa only [not_not, Set.ofPred_mem_eq] using hE.measure_zero μ
    exact hAE.mono hControl
  have hInner (k : ℕ) : ∃ s : ℝ≥0, (k : ℝ) < s ∧ (s : ℝ) < (k : ℝ) + 1 ∧
      ∀ j, closedBall (Y j).root (s : ℝ) ⊆ closure (ball (Y j).root (s : ℝ)) ∧
        NullRadialBoundary (Y j).toPointedMeasured s := by
    obtain ⟨s, hs, hGoodS⟩ := exists_good_radius_in_interval hGood
      (k : ℝ) ((k : ℝ) + 1) (by positivity) (by linarith)
    have hp : 0 ≤ s := (show 0 ≤ (k : ℝ) by positivity).trans hs.1.le
    refine ⟨s.toNNReal, ?_, ?_, fun j => ?_⟩
    · simpa only [Real.coe_toNNReal s hp] using hs.1
    · simpa only [Real.coe_toNNReal s hp] using hs.2
    · simpa only [NullRadialBoundary, Real.coe_toNNReal s hp] using hGoodS j
  choose r hrLow hrHigh hrGood using hInner
  have hrPos (k : ℕ) : 0 < r k := by
    exact_mod_cast (show (0 : ℝ) < (r k : ℝ) from (Nat.cast_nonneg k).trans_lt (hrLow k))
  have hrStep (k : ℕ) : r k ≤ r (k + 1) := by
    have h := hrLow (k + 1)
    push_cast at h
    exact_mod_cast (hrHigh k).le.trans h.le
  have hrSelf (k : ℕ) : r k ≤ R k := by
    exact_mod_cast (show (r k : ℝ) ≤ R k by linarith [hrHigh k, hR k])
  have hrNext (k : ℕ) : r k ≤ R (k + 1) := (hrStep k).trans (hrSelf (k + 1))
  have hrInfinity : Tendsto (fun k => (r k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k => (hrLow k).le) tendsto_natCast_atTop_atTop
  let Z (k : ℕ) := (Y k).toProper.closedBall (r k)
  have hAdj (k : ℕ) : RootedMeasuredIsometry (Z k).toPointedMeasured
      ((Z (k + 1)).toProper.closedBall (r k)).toPointedMeasured := by
    have ha := good_radius_limit X (Y k) (r k) (R k) (hrPos k) (hrSelf k)
      (hrGood k k).1 (hrGood k k).2 (hY k)
    have hb := good_radius_limit X (Y (k + 1)) (r k) (R (k + 1)) (hrPos k) (hrNext k)
      (hrGood k (k + 1)).1 (hrGood k (k + 1)).2 (hY (k + 1))
    have he := rootedMeasuredIsometry_of_compact_class_eq (tendsto_nhds_unique ha hb)
    exact ProperZero.measured_trans he
      (nested_closedBall_measured_isometry (Y (k + 1)).toPointedMeasured _ _ (hrStep k))
  obtain ⟨P, hP⟩ := exists_proper_of_closedBall_chain Z r (monotone_nat_of_le_succ hrStep)
    hrInfinity (fun _ x => x.property) hAdj
  refine ⟨P, Y, R, r, hrInfinity, hrSelf, hY, hP, ?_⟩
  apply ProperCosts.ball_ghp_integral_tendsto_zero
  filter_upwards [hGood, ae_restrict_mem measurableSet_Ioi] with s hs hsPos
  obtain ⟨k, hk⟩ := (hrInfinity.eventually_ge_atTop s).exists
  have hsr : s.toNNReal ≤ r k := by exact_mod_cast (show (s.toNNReal : ℝ) ≤ r k by
    rwa [Real.coe_toNNReal s hsPos.le])
  have hρ : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hsPos.le
  have ha := good_radius_limit X (Y k) s.toNNReal (R k)
    (Real.toNNReal_pos.mpr hsPos) (hsr.trans (hrSelf k))
    (by simpa only [hρ] using (hs k).1)
    (by simpa only [NullRadialBoundary, hρ] using (hs k).2) (hY k)
  have hI := ProperZero.measured_trans
    (nested_closedBall_measured_isometry (Y k).toPointedMeasured _ _ hsr)
    (ProperZero.measured_trans (ProperZero.measured_closedBall (hP k) s.toNNReal)
      (ProperZero.measured_symm (nested_closedBall_measured_isometry P.toPointedMeasured _ _ hsr)))
  have hClass : toCompactGHP ((Y k).toProper.closedBall s.toNNReal) =
      toCompactGHP (P.closedBall s.toNNReal) := Quot.sound hI
  rw [hClass] at ha
  exact (compact_class_tendsto_iff (fun n => (X n).closedBall s.toNNReal)
    (P.closedBall s.toNNReal)).mp ha

end WP.V5.MeasuredGeometry.PolishConstruction
