import Papers.WP.Proof.Geometry.MeasuredGHPPolish.CompactCompletion
import Papers.WP.Proof.Geometry.CompactProperContinuity.Functor
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Almost every radius of a controlled local-GHP Cauchy sequence has
a compact measured limit; countably many independent radial conditions
can then be imposed simultaneously. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory TopologicalSpace Function
open scoped ENNReal NNReal Topology

namespace WP.V5.MeasuredGeometry.PolishConstruction

open CompactProper CompactGlobal

theorem ae_closedBall_cauchy (X : ℕ → ProperPointedMeasured)
    (hX : ∀ n, localGHP (X n) (X (n + 1)) ≤ (1 / 2 : ℝ) ^ n) :
    letI := compactClassMetric
    ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
      CauchySeq (fun n => toCompactGHP ((X n).closedBall r.toNNReal)) := by
  let : MetricSpace CompactGHP := compactClassMetric
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let d (n : ℕ) (r : ℝ) := compactGHP
    ((X n).closedBall r.toNNReal).toPointedMeasured
    ((X (n + 1)).closedBall r.toNNReal).toPointedMeasured
  let w (n : ℕ) (r : ℝ) := Real.exp (-r) * min 1 (d n r)
  have hd (n : ℕ) (r : ℝ) : 0 ≤ d n r := compact_ghp_nonneg _ _
  have hw (n : ℕ) (r : ℝ) : 0 ≤ w n r :=
    mul_nonneg (Real.exp_pos _).le (le_min zero_le_one (hd n r))
  have hwInt (n : ℕ) : Integrable (w n) μ := ProperCosts.ball_ghp_integrable (X n) (X (n + 1))
  let W (n : ℕ) (r : ℝ) := ENNReal.ofReal (w n r)
  have hW (n : ℕ) : AEMeasurable (W n) μ :=
    (hwInt n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hIntegral : (∫⁻ r, ∑' n, W n r ∂μ) < ∞ := by
    rw [lintegral_tsum hW]
    calc
      _ ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hwInt n) (ae_of_all μ (hw n))]
        exact ENNReal.ofReal_le_ofReal (hX n)
      _ < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
        exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hW) hIntegral.ne] with r hr
  have hWeight : Summable (fun n => w n r) := by
    simpa only [W, ENNReal.toReal_ofReal (hw _ _)] using ENNReal.summable_toReal hr.ne
  have hInverse : (Real.exp (-r))⁻¹ * Real.exp (-r) = 1 :=
    inv_mul_cancel₀ (Real.exp_pos _).ne'
  have hCap : Summable (fun n => min 1 (d n r)) := by
    simpa only [w, ← mul_assoc, hInverse, one_mul] using hWeight.mul_left (Real.exp (-r))⁻¹
  have hEventually : ∀ᶠ n in atTop, min 1 (d n r) < 1 :=
    hCap.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)
  have hUncap : (fun n => min 1 (d n r)) =ᶠ[atTop] (fun n => d n r) := by
    filter_upwards [hEventually] with n hn
    exact min_eq_right ((min_lt_iff.mp hn).resolve_left (lt_irrefl _)).le
  apply cauchySeq_of_summable_dist
  have hDist (n : ℕ) : dist (toCompactGHP ((X n).closedBall r.toNNReal))
      (toCompactGHP ((X (n + 1)).closedBall r.toNNReal)) = d n r :=
    CompactGHPQuotient.representative_inf_eq _ _
  simpa only [hDist] using (summable_congr_atTop hUncap).mp hCap

/-- Every compact metric measure space has null spheres and inward dense
closed metric balls outside a countable set of radii. -/
theorem countable_bad_compact_radii (Y : CompactPointedMeasured) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ r ∉ E,
      closedBall Y.root r ⊆ closure (ball Y.root r) ∧ Y.measure (sphere Y.root r) = 0 := by
  let E₁ := localMinimumValues (fun x : Y => dist x Y.root)
  let E₂ := {r : ℝ | Y.measure (sphere Y.root r) ≠ 0}
  have h₁ : E₁.Countable := localMinimumValues_countable _
  have h₂ : E₂.Countable := by
    have h := Measure.countable_meas_level_set_pos (μ := Y.measure)
      (g := fun x : Y => dist x Y.root) (by fun_prop)
    simpa only [E₂, ne_eq, ← pos_iff_ne_zero, sphere] using h
  refine ⟨E₁ ∪ E₂, h₁.union h₂, fun r hr => ⟨?_, ?_⟩⟩
  · exact closedBall_subset_closure_ball_of_not_localMinimumValue Y.root r
      (fun h => hr (Or.inl h))
  · by_contra h
    exact hr (Or.inr h)

/-- A positive-real almost-everywhere condition can be realized inside
any open interval of positive radii. -/
theorem exists_good_radius_in_interval {Good : ℝ → Prop}
    (h : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), Good r)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) : ∃ r ∈ Ioo a b, Good r := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hμ : μ (Ioo a b) ≠ 0 := by
    dsimp only [μ]
    have hSub : Ioo a b ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans_lt hx.1
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hSub, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  by_contra hh
  have hIncl : Ioo a b ⊆ {r | ¬ Good r} := fun r hr hG => hh ⟨r, hr, hG⟩
  exact hμ (measure_mono_null hIncl (ae_iff.mp h))

end WP.V5.MeasuredGeometry.PolishConstruction
