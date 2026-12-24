import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EndpointPowerBounds
import Papers.WP.Proof.Analysis.RatioSaddleCurvature
import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.PsiScale

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry.EndpointAux
open Set Filter Analysis WP.V5.Stage1.CuspEndpoint
open scoped Topology

theorem inverseY_open (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) xCritical) :
    inverseY x ∈ Ioo (0 : ℝ) y₀ := by
  have h := inverseY_branch x ⟨hx.1.le,hx.2⟩
  refine ⟨?_,h.1.2⟩
  by_contra hn
  have he : inverseY x=0 := le_antisymm (not_lt.mp hn) h.1.1
  rw [he,XR_zero] at h
  linarith [h.2,hx.1]

/-- Exact chain rules for the SAME actual first root and normalized action. -/
theorem log_identities (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) xCritical) :
    x * deriv (fun z => Real.log (endpointRho z)) x =
      -(A (inverseY x)*(Theta (inverseY x)+2)*Psi x) ∧
    x * deriv (fun z => Real.log (endpointZ z)) x = -Psi x := by
  let Y := inverseY x
  have hYi : Y ∈ Ico (0 : ℝ) y₀ := (inverseY_branch x ⟨hx.1.le,hx.2⟩).1
  have hYo : Y ∈ Ioo (0 : ℝ) y₀ := inverseY_open x hx
  have ha := a_pos Y hYi
  have hrp := r_pos Y hYi
  have hAp := marked_A_pos Y ⟨hYi.1,hYi.2.le⟩
  have hinv := inverseY_hasDerivAt_interior x ⟨hx.1.le,hx.2⟩
  have hr := ((r_hasDerivAt_open_parameter Y hYo).log hrp.ne').comp x hinv
  change HasDerivAt (fun z => Real.log (endpointRho z))
    ((-(Theta Y+2)/r Y)*(a Y)⁻¹) x at hr
  have hz := (logNormalizedAction_hasDerivAt_open_parameter Y hYo).comp x hinv
  change HasDerivAt (fun z => Real.log (endpointZ z))
    ((-1/(A Y*r Y))*(a Y)⁻¹) x at hz
  have hpsi : Psi x=x/(A Y*a Y*r Y) := by
    have h := Psi_XR_eq_kernel_ratio Y hYi
    rw [(inverseY_branch x ⟨hx.1.le,hx.2⟩).2] at h
    exact h
  constructor
  · rw [hr.deriv,hpsi]
    change x * (-(Theta Y+2)/r Y*(a Y)⁻¹) =
      -(A Y*(Theta Y+2)*(x/(A Y*a Y*r Y)))
    field_simp [ha.ne',hrp.ne',hAp.ne'] <;> ring
  · rw [hz.deriv,hpsi]
    field_simp [ha.ne',hrp.ne',hAp.ne'] <;> ring

/-- The actual global curvature inequality controls both logarithmic slopes. -/
theorem log_slope_bound (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) xCritical) :
    |x * deriv (fun z => Real.log (endpointRho z)) x| +
      |x * deriv (fun z => Real.log (endpointZ z)) x| ≤ (7/3 : ℝ)*Psi x := by
  let Y := inverseY x
  have hY : Y ∈ Ico (0 : ℝ) y₀ := (inverseY_branch x ⟨hx.1.le,hx.2⟩).1
  have ha := a_pos Y hY
  have hr := r_pos Y hY
  have hA := marked_A_pos Y ⟨hY.1,hY.2.le⟩
  have hTheta := marked_Theta_pos Y ⟨hY.1,hY.2.le⟩
  have hpsi : 0 ≤ Psi x := by
    have he := Psi_XR_eq_kernel_ratio Y hY
    rw [(inverseY_branch x ⟨hx.1.le,hx.2⟩).2] at he
    rw [he]
    exact div_nonneg hx.1.le (mul_pos (mul_pos hA ha) hr).le
  have hM : 0 ≤ A Y*(Theta Y+2) := mul_nonneg hA.le (by linarith)
  have hcoeff : A Y*(Theta Y+2) ≤ (4/3 : ℝ) := by
    have h := ratioSaddleDefect_lower Y hY
    dsimp only [ratioSaddleDefect] at h
    nlinarith
  have hi := log_identities x hx
  rw [hi.1,hi.2,abs_neg,abs_neg,
    abs_of_nonneg (mul_nonneg hM hpsi),abs_of_nonneg hpsi]
  change A Y*(Theta Y+2)*Psi x+Psi x ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hcoeff hpsi]

theorem eventual_log_bound :
    ∀ᶠ x in 𝓝[<] xCritical,
      |x * deriv (fun z => Real.log (endpointRho z)) x| +
        |x * deriv (fun z => Real.log (endpointZ z)) x| ≤ 7/(1-x/xCritical) := by
  have he := critical_Psi_epsilon_tendsto.eventually_lt_const
    (by norm_num : (5/4 : ℝ) < 2)
  filter_upwards [he,self_mem_nhdsWithin,
    (eventually_gt_nhds xCritical_pos_parameter).filter_mono nhdsWithin_le_nhds]
    with x hx hxc hxp
  have hε : 0 < 1-x/xCritical :=
    sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hxc)
  apply (le_div_iff₀ hε).mpr
  calc
    _ ≤ ((7/3 : ℝ)*Psi x)*(1-x/xCritical) :=
      mul_le_mul_of_nonneg_right (log_slope_bound x ⟨hxp,hxc⟩) hε.le
    _ = (7/3 : ℝ)*(Psi x*(1-x/xCritical)) := by ring
    _ ≤ (7/3 : ℝ)*2 := mul_le_mul_of_nonneg_left hx.le (by norm_num)
    _ ≤ 7 := by norm_num

end WP.V5.DenseGeometry.EndpointAux
