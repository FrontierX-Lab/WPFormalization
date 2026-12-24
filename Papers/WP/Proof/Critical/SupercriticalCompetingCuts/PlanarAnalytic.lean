import Papers.WP.Proof.Volumes.StringFlowProof
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped Classical
namespace WP.V5.CompetingCuts
open WP

/-- Uniform Cauchy control for ALL planar derivative orders on the genuine
fixed compact disk. No derivative-bound or canonical family is input. -/
theorem planar_all_derivatives_compact (P : PsiTheory) (b : ℝ)
    (_hb0 : 0 ≤ b) (hb : b < xCritical) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ r : ℕ, ∀ z : ℂ, ‖z‖ ≤ b →
      ‖iteratedDeriv r (Phi P 0) z‖ ≤ C*D^r*(r.factorial:ℝ) := by
  let d : ℝ := (xCritical-b)/3
  have hd : 0 < d := by dsimp [d];linarith
  have hbd : b+d < xCritical := by dsimp [d];linarith
  have hcont : ContinuousOn (Phi P 0) (closedBall 0 (b+d)) := by
    intro z hz
    have hn : ‖z‖ < xCritical := by
      have hh : ‖z‖ ≤ b+d := by simpa only [mem_closedBall,dist_zero_right] using hz
      exact hh.trans_lt hbd
    exact (Phi_analyticAt_open_disk P 0 z hn).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) (b+d)).exists_bound_of_continuousOn hcont
  let C : ℝ := |B|+1
  have hC : 0 < C := by dsimp [C];positivity
  have hBC : B ≤ C := by dsimp [C];linarith [le_abs_self B]
  refine ⟨C,d⁻¹,hC,inv_pos.mpr hd,?_⟩
  intro r z hz
  have hnorm (w : ℂ) (hw : w ∈ closedBall z d) : ‖w‖ ≤ b+d := by
    have hdist : ‖w-z‖ ≤ d := by simpa only [mem_closedBall,dist_eq_norm] using hw
    calc
      _ = ‖(w-z)+z‖ := by congr 1;ring
      _ ≤ ‖w-z‖+‖z‖ := norm_add_le _ _
      _ ≤ d+b := add_le_add hdist hz
      _ = _ := add_comm _ _
  have hf : DifferentiableOn ℂ (Phi P 0) (closedBall z d) := by
    intro w hw
    exact (Phi_analyticAt_open_disk P 0 w ((hnorm w hw).trans_lt hbd)).differentiableAt.differentiableWithinAt
  have hSphere (w : ℂ) (hw : w ∈ sphere z d) : ‖Phi P 0 w‖ ≤ C := by
    have hn := hnorm w (sphere_subset_closedBall hw)
    exact (hB w (by simpa only [mem_closedBall,dist_zero_right] using hn)).trans hBC
  have ht := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le r hd
    ((hf.mono closure_ball_subset_closedBall).diffContOnCl) hSphere
  apply ht.trans_eq
  rw [inv_pow]
  ring

end WP.V5.CompetingCuts
