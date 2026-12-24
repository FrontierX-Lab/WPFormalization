import Papers.WP.Proof.Analysis.Cohomology.GlobalTwoCohomology
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A genuine smooth compactly supported partition in the two actual projective
coordinates. The reciprocal-chart cutoff extends smoothly across its origin. -/
noncomputable section
namespace WP.Geometry.ProjectiveStokes
open ProjectiveDeRham SmoothForms Filter Set Metric
open scoped ContDiff Topology

def finiteBump : ContDiffBump (0 : ℂ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

def finiteCutoff : ℂ → ℝ := finiteBump

def infinityCutoff (z : ℂ) : ℝ := if z = 0 then 1 else 1 - finiteCutoff z⁻¹

theorem finiteCutoff_smooth : ContDiff ℝ ∞ finiteCutoff := finiteBump.contDiff
theorem finiteCutoff_compact : HasCompactSupport finiteCutoff := finiteBump.hasCompactSupport

theorem finiteCutoff_eq_one {z : ℂ} (hz : ‖z‖ ≤ 1) : finiteCutoff z = 1 :=
  finiteBump.one_of_mem_closedBall (by simpa only [mem_closedBall_zero_iff, finiteBump] using hz)

theorem finiteCutoff_eq_zero {z : ℂ} (hz : 2 ≤ ‖z‖) : finiteCutoff z = 0 :=
  finiteBump.zero_of_le_dist (by simpa only [dist_zero_right, finiteBump] using hz)

theorem infinityCutoff_eq_one {z : ℂ} (hz : ‖z‖ < 1 / 2) : infinityCutoff z = 1 := by
  by_cases h0 : z = 0
  · simp [infinityCutoff, h0]
  · rw [infinityCutoff, ite_eq_right h0, finiteCutoff_eq_zero, sub_zero]
    rw [norm_inv]
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr h0
    have hh := one_div_le_one_div_of_le hn (le_of_lt hz)
    norm_num [one_div] at hh
    exact hh

theorem infinityCutoff_eq_zero {z : ℂ} (hz : 1 ≤ ‖z‖) : infinityCutoff z = 0 := by
  have h0 : z ≠ 0 := by intro h; subst z; norm_num at hz
  rw [infinityCutoff, ite_eq_right h0, finiteCutoff_eq_one, sub_self]
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ hz

theorem infinityCutoff_eventually_one : infinityCutoff =ᶠ[𝓝 (0 : ℂ)] 1 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
  exact infinityCutoff_eq_one (by simpa only [mem_ball_zero_iff] using hz)

theorem infinityCutoff_smooth : ContDiff ℝ ∞ infinityCutoff := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    exact contDiffAt_const.congr_of_eventuallyEq infinityCutoff_eventually_one
  · have he : infinityCutoff =ᶠ[𝓝 z] (fun x : ℂ => 1 - finiteCutoff x⁻¹) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with x hx
      simp only [infinityCutoff, hx, ↓reduceIte]
    exact (contDiffAt_const.sub (finiteCutoff_smooth.contDiffAt.comp z
      (contDiffAt_id.inv hz))).congr_of_eventuallyEq he

theorem infinityCutoff_compact : HasCompactSupport infinityCutoff := by
  apply (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  apply mem_closedBall_zero_iff.mpr
  by_contra h
  exact hz (infinityCutoff_eq_zero (le_of_lt (lt_of_not_ge h)))

/-- The two coordinate cutoffs sum to one at the same projective point. -/
theorem partition_on_overlap (z : ℂ) (hz : z ≠ 0) :
    finiteCutoff z + infinityCutoff z⁻¹ = 1 := by
  simp only [infinityCutoff, inv_ne_zero hz, ↓reduceIte, inv_inv]
  ring

theorem finiteCutoff_eventually_one : finiteCutoff =ᶠ[𝓝 (0 : ℂ)] 1 :=
  finiteBump.eventuallyEq_one

end WP.Geometry.ProjectiveStokes
