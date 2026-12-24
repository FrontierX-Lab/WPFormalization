import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalPhysicalRelativeRegularTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedGreenUniformTails

/-! The exact Abel diagonal gives the original continuous quotient
kernel on the real Euler ray. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped MatrixGroups UpperHalfPlane NNReal
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel
open WP.V5.Spectral.FunnelWaistBorel

namespace WP.V5.Spectral.SchulzeExact

set_option maxHeartbeats 650000 in
-- The original marked words are identified in both variables of the quotient kernel.
/-- The original signed Abel Green kernel is jointly continuous in
both true quotient variables at every real initial spectral pair. -/
theorem continuous_actual_original_abel_green_kernel
    (s : ℝ≥0) (r w : ℝ) (hr : 1 < r) (hw : 1 < w) :
    let Γ := sourceGroup s
    let d := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
    Continuous (Function.uncurry (orbitRegularizedGreenDifferenceKernel Γ
      (originalInitialGreenDifferenceProfile r w d))) := by
  let Γ := sourceGroup s
  let _ := literalNormalSourceFamily.discrete s
  let _ := literalNormalSourceFamily.free s
  let d := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
  let P := originalInitialGreenDifferenceProfile r w d
  let K := orbitRegularizedGreenDifferenceKernel Γ P
  let π := OrbitSurface.projection Γ
  have hP : ContinuousOn P (Ici 0) := continuousOn_original_initial_green_abel_profile r w hr hw
  obtain ⟨C₁,hC₁,hTail₁⟩ := free_hyperbolic_green_exp_bound r hr
  obtain ⟨C₂,hC₂,hTail₂⟩ := free_hyperbolic_green_exp_bound w hw
  have hLog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hTail (t : ℝ) (ht : Real.log 4 ≤ t) : ‖P t‖ ≤ (C₁+C₂)*Real.exp (-min r w*t) := by
    have ht₀ := hLog.trans_le ht
    change ‖Function.update (fun y : ℝ => freeHyperbolicGreenProfile (r : ℂ) y -
      freeHyperbolicGreenProfile (w : ℂ) y) 0 d t‖ ≤ _
    rw [Function.update_of_ne ht₀.ne']
    refine (norm_sub_le _ _).trans ((add_le_add (hTail₁ t ht) (hTail₂ t ht)).trans ?_)
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left r w)) ht₀.le)) hC₁)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right r w)) ht₀.le)) hC₂)
  have hUp := (continuous_marked_exponential_green_profile P hP (min r w) (Real.log 4)
    (C₁+C₂) (lt_min hr hw) hLog.le (add_nonneg hC₁ hC₂) hTail).comp
      (continuous_const.prodMk continuous_id : Continuous (fun x : ℍ × ℍ => (s,x)))
  change Continuous (Function.uncurry K)
  let hπ := OrbitSurface.isOpenQuotientMap_projection Γ
  apply (hπ.prodMap hπ).isQuotientMap.continuous_iff.mpr
  apply hUp.congr
  intro x
  change (∑' j : FreeGroup Bool, P (dist x.1 (wordMatrix (s : ℝ) j • x.2))) = K (π x.1) (π x.2)
  rw [show K (π x.1) (π x.2) = _ from
    orbit_regularized_green_difference_projection Γ P x.1 x.2]
  exact (originalWordEquiv s).toEquiv.tsum_eq (fun g => P (dist x.1 (g • x.2)))

end WP.V5.Spectral.SchulzeExact
