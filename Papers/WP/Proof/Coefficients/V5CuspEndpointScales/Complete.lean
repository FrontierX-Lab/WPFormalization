import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.PsiScale
import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.CriticalRatios
import Mathlib.Analysis.Asymptotics.Lemmas

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.CuspEndpoint
open Set Filter Asymptotics Analysis
open scoped Topology

lemma two_sided_power_comparison {l : Filter ℕ} (f ε : ℕ → ℝ) (q c : ℝ)
    (hε : ∀ᶠ j in l, 0 < ε j)
    (h : Tendsto (fun j => f j / Real.rpow (ε j) q) l (𝓝 c)) (hc : c ≠ 0) :
    f =O[l] (fun j => Real.rpow (ε j) q) ∧
      (fun j => Real.rpow (ε j) q) =O[l] f := by
  refine ⟨isBigO_of_div_tendsto_nhds ?_ c h,
    isBigO_of_div_tendsto_nhds_of_ne_zero h hc⟩
  filter_upwards [hε] with j hj
  exact fun he => False.elim ((Real.rpow_pos_of_pos hj q).ne' he)

/-- The original parent-saddle endpoint scales, with no rate-of-approach
restriction and no new asymptotic assumptions. -/
theorem cusp_parent_endpoint_scales_proved (gs ns : ℕ → ℕ) (xs : ℕ → ℝ)
    (hg : Tendsto gs atTop atTop)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop)
    (hx : ∀ᶠ j in atTop, xs j ∈ Ioo (0 : ℝ) xCritical ∧
      (2 * (gs j : ℝ) - 1) * Psi (xs j) = (ns j : ℝ) - 1) :
    Tendsto (fun j => (1 - xs j / xCritical) / (5 * (gs j : ℝ) / (2 * (ns j : ℝ))))
      atTop (𝓝 1) ∧
    ((fun j => r (inverseY (xs j))) =O[atTop]
      (fun j => Real.rpow (1 - xs j / xCritical) (1/2 : ℝ))) ∧
    ((fun j => Real.rpow (1 - xs j / xCritical) (1/2 : ℝ)) =O[atTop]
      (fun j => r (inverseY (xs j)))) ∧
    ((fun j => Z (inverseY (xs j))) =O[atTop]
      (fun j => Real.rpow (1 - xs j / xCritical) (5/4 : ℝ))) ∧
    ((fun j => Real.rpow (1 - xs j / xCritical) (5/4 : ℝ)) =O[atTop]
      (fun j => Z (inverseY (xs j)))) := by
  have hY := parent_coordinate_tendsto gs ns xs hg hdensity hx
  have hε : ∀ᶠ j in atTop, 0 < 1 - xs j / xCritical := hx.mono fun j hj =>
    sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hj.1.2)
  have hr : Tendsto (fun j => r (inverseY (xs j)) /
      Real.rpow (1 - xs j / xCritical) (1/2 : ℝ)) atTop
      (𝓝 (3 / Real.rpow ((criticalB / 2) / xCritical) (1/2 : ℝ))) := by
    apply (critical_root_cusp_ratio.comp hY).congr'
    filter_upwards [hx] with j hj
    dsimp only [Function.comp_def]
    rw [(inverseY_branch (xs j) ⟨hj.1.1.le,hj.1.2⟩).2]
  have hZ : Tendsto (fun j => Z (inverseY (xs j)) /
      Real.rpow (1 - xs j / xCritical) (5/4 : ℝ)) atTop
      (𝓝 (((2/15 : ℝ) * criticalB * Real.rpow 3 (3/2 : ℝ)) /
        Real.rpow ((criticalB / 2) / xCritical) (5/4 : ℝ))) := by
    apply (critical_action_cusp_ratio.comp hY).congr'
    filter_upwards [hx] with j hj
    dsimp only [Function.comp_def]
    rw [(inverseY_branch (xs j) ⟨hj.1.1.le,hj.1.2⟩).2]
  have hk : 0 < (criticalB / 2) / xCritical := by positivity [criticalB_pos,xCritical_pos_parameter]
  have hrc : 0 < 3 / Real.rpow ((criticalB / 2) / xCritical) (1/2 : ℝ) := by
    exact div_pos (by norm_num) (Real.rpow_pos_of_pos hk _)
  have hZc : 0 < ((2/15 : ℝ) * criticalB * Real.rpow 3 (3/2 : ℝ)) /
      Real.rpow ((criticalB / 2) / xCritical) (5/4 : ℝ) := by
    exact div_pos (mul_pos (mul_pos (by norm_num) criticalB_pos)
      (Real.rpow_pos_of_pos (by norm_num) _)) (Real.rpow_pos_of_pos hk _)
  have hrr := two_sided_power_comparison _ _ _ _ hε hr hrc.ne'
  have hZZ := two_sided_power_comparison _ _ _ _ hε hZ hZc.ne'
  exact ⟨parent_epsilon_scale_tendsto gs ns xs hg hdensity hx,hrr.1,hrr.2,hZZ.1,hZZ.2⟩

end WP.V5.Stage1.CuspEndpoint
