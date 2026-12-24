import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePointClockLaw
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The original finite distance and negative minimum have the same
weak limits, with an explicit Lipschitz bound at every finite size. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

/-- Scale an integer-valued finite law by the prescribed real coefficient. -/
def scaledIntegerLaw (a : ℝ) (p : PMF ℤ) : ProbabilityMeasure ℝ :=
  ⟨p.toMeasure.map (fun z : ℤ => a * z),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance⟩

/-- The sample size is one plus the index, so that all the original maps are nonempty. -/
def zeroRankLaw (a : ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  scaledIntegerLaw a ((uniformPlaneLabelledTree (n + 1)).bind fun q =>
    (PMF.uniformOfFintype (Fin (n + 1 + 2))).map (pointIndexDistance (Nat.succ_pos n) q))

def negativeMinimumLaw (a : ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  scaledIntegerLaw a
    ((uniformPlaneLabelledTree (n + 1)).map (finiteNegativeMinimum (Nat.succ_pos n)))

private theorem integral_scaled (a : ℝ) (p : PMF (ℤ × ℤ)) (f : ℤ × ℤ → ℤ)
    (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ z, g z ∂(scaledIntegerLaw a (p.map f))) =
      ∫ x, g (a * f x) ∂p.toMeasure := by
  change (∫ z, g z ∂((p.map f).toMeasure.map fun y : ℤ => a * y)) = _
  rw [integral_map (measurable_of_countable _).aemeasurable hg.aestronglyMeasurable,
    ← PMF.toMeasure_map f p (measurable_of_countable f)]
  exact integral_map (measurable_of_countable f).aemeasurable
    (measurable_of_countable (fun z : ℤ => g (a * z))).aestronglyMeasurable

private theorem coupling_lipschitz (a : ℝ) (p : PMF (ℤ × ℤ))
    (h : ∀ z ∈ p.support, z.2 ≤ z.1 ∧ z.1 ≤ z.2 + 1)
    (f : ℝ → ℝ) {L : NNReal} (hf : LipschitzWith L f)
    (M : ℝ) (hM : ∀ x y, dist (f x) (f y) ≤ M) :
    dist (∫ z, f z ∂(scaledIntegerLaw a (p.map Prod.fst)))
      (∫ z, f z ∂(scaledIntegerLaw a (p.map Prod.snd))) ≤ (L : ℝ) * |a| := by
  have hInt (g : ℤ × ℤ → ℤ) :
      Integrable (fun x => f (a * g x)) p.toMeasure := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      (M + ‖f 0‖) (ae_of_all _ fun x => ?_)
    exact (norm_le_norm_sub_add (f (a * g x)) (f 0)).trans
      (add_le_add_left (by rw [← dist_eq_norm]; exact hM _ _) _)
  rw [integral_scaled _ _ _ _ hf.continuous.measurable,
    integral_scaled _ _ _ _ hf.continuous.measurable, dist_eq_norm,
    ← integral_sub (hInt Prod.fst) (hInt Prod.snd)]
  have hA : ∀ᵐ x ∂p.toMeasure, x ∈ p.support := by
    rw [ae_iff]
    exact (p.toMeasure_apply_eq_zero_iff (Set.to_countable _).measurableSet).mpr
      (Set.disjoint_left.mpr fun _ hx hn => hn hx)
  have hB : ∀ᵐ x ∂p.toMeasure, ‖f (a * x.1) - f (a * x.2)‖ ≤ (L : ℝ) * |a| := by
    filter_upwards [hA] with x hx
    obtain ⟨h₁, h₂⟩ := h x hx
    have hle : |(x.1 : ℝ) - x.2| ≤ 1 := by
      have hl : (x.2 : ℝ) ≤ x.1 := by exact_mod_cast h₁
      have hu : (x.1 : ℝ) ≤ x.2 + 1 := by exact_mod_cast h₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← dist_eq_norm]
    apply (hf.dist_le_mul _ _).trans
    apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
    rw [Real.dist_eq, ← mul_sub, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hle
  simpa using norm_integral_le_of_norm_le_const hB

/-- For each bounded Lipschitz test, the one-bit ambiguity in the original
rooted map is at most one scaled unit of distance. -/
theorem original_distance_lipschitz (a : ℝ) (n : ℕ)
    (f : ℝ → ℝ) {L : NNReal} (hf : LipschitzWith L f)
    (M : ℝ) (hM : ∀ x y, dist (f x) (f y) ≤ M) :
    dist (∫ z, f z ∂(zeroRankLaw a n)) (∫ z, f z ∂(negativeMinimumLaw a n)) ≤
      (L : ℝ) * |a| := by
  obtain ⟨p, hp, hq, h⟩ := original_plane_tree_uniform_rank_coupled (Nat.succ_pos n)
  unfold zeroRankLaw negativeMinimumLaw
  rw [← hp, ← hq]
  exact coupling_lipschitz a p h f hf M hM

/-- This applies to every sequence of scales tending to zero, in
particular to subsequences used in joint extractions of the map metric. -/
theorem original_distance_tendsto_iff (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (μ : ProbabilityMeasure ℝ) :
    Tendsto (fun n => zeroRankLaw (a n) n) atTop (𝓝 μ) ↔
      Tendsto (fun n => negativeMinimumLaw (a n) n) atTop (𝓝 μ) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto,
    tendsto_iff_forall_lipschitz_integral_tendsto]
  refine forall_congr' fun f => forall_congr' fun ⟨M, hM⟩ => forall_congr' fun ⟨L, hL⟩ => ?_
  apply tendsto_iff_of_dist
  have hL0 : Tendsto (fun n => (L : ℝ) * |a n|) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (L : ℝ))).mul ha.abs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL0
    (fun _ => dist_nonneg) (fun n => original_distance_lipschitz (a n) n f hL M hM)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
