import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakRim

/-! Passing first to a positive moment and then to the remaining boundary cutoffs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


variable {f μ : RealModel d → ℝ}

theorem rise_limit (hi : Integrable f) (hm : Measurable μ)
    (hp : ∀ᵐ x, f x ≠ 0 → 0 < μ x) :
    (∀ s, Integrable (fun x => rise s (μ x) * f x)) ∧
      Tendsto (fun s => ∫ x, rise s (μ x) * f x) (𝓝[>] 0) (𝓝 (∫ x, f x)) := by
  have h₁ (s : ℝ) : AEStronglyMeasurable (fun x => rise s (μ x) * f x) :=
    (((rise_smooth s).continuous.measurable.comp hm).aestronglyMeasurable).mul
      hi.aestronglyMeasurable
  have h₂ (s : ℝ) : ∀ᵐ x, ‖rise s (μ x) * f x‖ ≤ ‖f x‖ := by
    filter_upwards with x
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ rise s (μ x) from Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  refine ⟨fun s => hi.mono (h₁ s) (h₂ s),
    tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall h₁)
      (Eventually.of_forall h₂) hi.norm ?_⟩
  filter_upwards [hp] with x hx
  apply tendsto_nhds_of_eventually_eq
  by_cases h : f x = 0
  · simp [h]
  have hh := hx h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < μ x / 2 by positivity))] with s hs hs'
  rw [rise_right (show 0 < s from hs) (show 2 * s ≤ μ x by
    linarith [show s < _ from hs']), one_mul]

theorem cutoff_limit {M : Set E} (hM : IsOpen M) (hf : Integrable f)
    (hs : ∀ᵐ x, f x ≠ 0 → x ∈ M) (χ : ℕ → E → ℝ)
    (hh : ∀ j, ∀ x ∈ M, ContDiffAt ℝ 1 (χ j) x ∧ ‖χ j x‖ ≤ 1)
    (hl : ∀ x ∈ M, Tendsto (fun j => χ j x) atTop (𝓝 1)) :
    (∀ j, Integrable (fun x => χ j x * f x)) ∧
      Tendsto (fun j => ∫ x, χ j x * f x) atTop (𝓝 (∫ x, f x)) := by
  have hm (j : ℕ) : AEStronglyMeasurable (fun x => χ j x * f x) := by
    have hc : ContinuousOn (χ j) M := fun x hx =>
      (hh j x hx).1.continuousAt.continuousWithinAt
    have hd : Measurable (M.indicator (χ j)) := by
      apply measurable_of_restrict_of_restrict_compl hM.measurableSet
      · rw [show M.domRestrict (M.indicator (χ j)) = M.domRestrict (χ j) from
          funext fun y => indicator_of_mem y.prop _]
        exact hc.domRestrict.measurable
      rw [show Mᶜ.domRestrict (M.indicator (χ j)) = fun _ => 0 from
        funext fun y => indicator_of_notMem y.prop _]
      exact measurable_const
    refine (hd.aestronglyMeasurable.mul hf.aestronglyMeasurable).congr ?_
    filter_upwards [hs] with x hx
    by_cases he : f x = 0
    · simp [he]
    simp [indicator_of_mem (hx he)]
  have hb (j) : ∀ᵐ x, ‖χ j x * f x‖ ≤ ‖f x‖ := by
    filter_upwards [hs] with x hx
    by_cases he : f x = 0
    · simp [he]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hh j x (hx he)).2
  refine ⟨fun j => hf.mono (hm j) (hb j),
    tendsto_integral_of_dominated_convergence _ hm hf.norm hb ?_⟩
  filter_upwards [hs] with x hx
  by_cases he : f x = 0
  · simp [he]
  simpa using (hl x (hx he)).mul_const (f x)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
