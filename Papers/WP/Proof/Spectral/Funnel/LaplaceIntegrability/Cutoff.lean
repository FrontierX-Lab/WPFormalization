import Papers.WP.Proof.Spectral.Funnel.LaplaceIntegrability.Weighted
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! Explicit compact continuous, increasing physical Laplace cutoffs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FunnelLaplace
open Set Filter Real MeasureTheory
open scoped _root_.Topology CompactlySupported

def realLaplace (a u : ℝ) : ℝ := exp (-(a-1/2)*|u|)

def tent (n : ℕ) (u : ℝ) : ℝ := max (1-|u|/((n:ℝ)+1)) 0

theorem tent_nonneg (n : ℕ) (u : ℝ) : 0 ≤ tent n u := le_max_right _ _

theorem tent_le_one (n : ℕ) (u : ℝ) : tent n u ≤ 1 := by
  apply max_le _ (by norm_num)
  have h : 0 ≤ |u|/((n:ℝ)+1) := div_nonneg (abs_nonneg _) (by positivity)
  linarith

theorem tent_monotone (u : ℝ) : Monotone (fun n => tent n u) := by
  intro m n hmn
  apply max_le_max_right
  have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
  have hle : (m:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hmn 1
  have hd := div_le_div_of_nonneg_left (abs_nonneg u) hm hle
  linarith

theorem tent_tendsto_one (u : ℝ) : Tendsto (fun n => tent n u) atTop (𝓝 1) := by
  have hd : Tendsto (fun n : ℕ => |u|/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right (atTop : Filter ℕ) (1:ℝ) tendsto_natCast_atTop_atTop)
  have h : Tendsto (fun n : ℕ => max (1-|u|/((n:ℝ)+1)) 0) atTop (𝓝 (max ((1:ℝ)-0) 0)) :=
    (tendsto_const_nhds.sub hd).max tendsto_const_nhds
  simpa only [tent,sub_zero,max_eq_left (by norm_num : (0:ℝ) ≤ 1)] using h

def laplaceCutoff (a : ℝ) (n : ℕ) : C_c(ℝ,ℝ) where
  toFun u := realLaplace a u*tent n u
  continuous_toFun := by unfold realLaplace tent; fun_prop
  hasCompactSupport' := by
    apply HasCompactSupport.mul_left
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Icc (-((n:ℝ)+1)) ((n:ℝ)+1)))
    intro u hu
    have hlt : |u| < (n:ℝ)+1 := by
      have hne : tent n u ≠ 0 := hu
      have hpos : 0 < 1-|u|/((n:ℝ)+1) := by
        by_contra h
        exact hne (max_eq_right (le_of_not_gt h))
      have hd : |u|/((n:ℝ)+1) < 1 := by linarith
      exact (div_lt_one (by positivity)).mp hd
    exact ⟨(abs_lt.mp hlt).1.le,(abs_lt.mp hlt).2.le⟩

theorem laplaceCutoff_nonneg (a : ℝ) (n : ℕ) (u : ℝ) : 0 ≤ laplaceCutoff a n u :=
  mul_nonneg (exp_pos _).le (tent_nonneg n u)

theorem laplaceCutoff_le (a : ℝ) (n : ℕ) (u : ℝ) : laplaceCutoff a n u ≤ realLaplace a u := by
  change realLaplace a u*tent n u ≤ realLaplace a u
  exact mul_le_of_le_one_right (exp_pos _).le (tent_le_one n u)

theorem laplaceCutoff_monotone (a u : ℝ) : Monotone (fun n => laplaceCutoff a n u) := by
  intro m n h
  exact mul_le_mul_of_nonneg_left (tent_monotone u h) (exp_pos _).le

theorem laplaceCutoff_tendsto (a u : ℝ) :
    Tendsto (fun n => laplaceCutoff a n u) atTop (𝓝 (realLaplace a u)) := by
  simpa only [laplaceCutoff,CompactlySupportedContinuousMap.coe_mk,ContinuousMap.coe_mk,mul_one] using tendsto_const_nhds.mul (tent_tendsto_one u)
end WP.V5.Spectral.FunnelLaplace
