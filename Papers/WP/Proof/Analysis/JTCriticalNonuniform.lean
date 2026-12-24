import Papers.WP.Proof.Analysis.JTCriticalReplacement
import Papers.WP.Proof.Analysis.ChainParameterProfile
import Papers.WP.Proof.Volumes.TransportPrimitive

/-! The leading JT critical power cannot replace the full action uniformly
in simultaneous large-genus and critical-edge limits. -/

noncomputable section
open Set Filter
open scoped Topology
namespace WP.Analysis

private lemma critical_identity_impossible
    (h : EqOn (fun x => 5 * J x) (fun x => 4 * xCritical + XR x) (Ico 0 y₀)) :
    False := by
  have h0 : (0 : ℝ) ∈ Ico 0 y₀ := ⟨le_rfl, y₀_pos⟩
  have hd := (J_analyticAt_interior 0 h0).differentiableAt.hasDerivAt.const_mul 5
  have he := (XR_hasDerivAt 0).const_add (4 * xCritical)
  have hdw : HasDerivWithinAt (fun x => 5 * J x) (a 0) (Ico 0 y₀) 0 :=
    he.hasDerivWithinAt.congr h (h h0)
  have hdiff := uniqueDiffOn_Ico 0 y₀ 0 h0
  have hu := (hd.hasDerivWithinAt.derivWithin hdiff).symm.trans (hdw.derivWithin hdiff)
  rw [a_zero] at hu
  have hJ := chain_J_Delta_derivative_identity 0 h0
  rw [Delta, T_zero_value, J_zero_value, XR_zero, T_deriv_zero_value] at hJ
  have hπ : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hv : deriv J 0 = 1/5 := by linarith
  rw [hv] at hJ
  linarith

private lemma critical_identity_local {Y : ℝ} (hY : Y ∈ Ioo 0 y₀)
    (he : Z =ᶠ[𝓝 Y] jtCriticalAction) : 5 * J Y = 4 * xCritical + XR Y := by
  have hg : 0 < xCritical - XR Y :=
    sub_pos.mpr (XR_strictMonoOn hY.2.le (by simp) hY.2)
  have hlog : (fun x => Real.log jtCriticalActionConstant +
      (5/4 : ℝ) * Real.log (xCritical - XR x)) =ᶠ[𝓝 Y] (fun x => Real.log (Z x)) := by
    filter_upwards [he, isOpen_Ioo.mem_nhds hY] with x hx hx'
    have h : 0 < xCritical - XR x :=
      sub_pos.mpr (XR_strictMonoOn hx'.2.le (by simp) hx'.2)
    rw [hx, jtCriticalAction, Real.rpow_eq_pow, Real.log_mul jtCriticalActionConstant_pos.ne'
      (Real.rpow_pos_of_pos h _).ne', Real.log_rpow h]
  have hd := ((((XR_hasDerivAt Y).const_sub xCritical).log hg.ne').const_mul
    (5/4 : ℝ)).const_add (Real.log jtCriticalActionConstant)
  have hz : HasDerivAt (fun x => Real.log (Z x)) (-1 / (A Y * r Y)) Y :=
    logNormalizedAction_hasDerivAt_open_parameter Y hY
  have hu := (hd.congr_of_eventuallyEq hlog.symm).unique hz
  have hYi : Y ∈ Ico 0 y₀ := ⟨hY.1.le, hY.2⟩
  have hA := marked_A_pos Y ⟨hY.1.le, hY.2.le⟩
  have hr := r_pos Y hYi
  field_simp [hg.ne', hA.ne', hr.ne'] at hu
  linarith only [hu, J_sub_XR_eq_Aar Y hYi]

private lemma critical_action_differs (ε : ℝ) (hε : 0 < ε) :
    ∃ Y ∈ Ioo 0 y₀, y₀ - Y < ε ∧ Z Y ≠ jtCriticalAction Y := by
  by_contra! h
  have hb : max 0 (y₀ - ε) < y₀ := max_lt y₀_pos (by linarith)
  obtain ⟨b, hleft, hright⟩ := exists_between hb
  have hI : b ∈ Ioo (max 0 (y₀ - ε)) y₀ := ⟨hleft, hright⟩
  have hEq : EqOn Z jtCriticalAction (Ioo (max 0 (y₀ - ε)) y₀) := by
    intro Y hY
    obtain ⟨hpos, hnear⟩ := max_lt_iff.mp hY.1
    exact h Y ⟨hpos, hY.2⟩ (by linarith)
  have h1 : AnalyticOnNhd ℝ (fun x => 5 * J x) (Ico 0 y₀) :=
    fun x hx => analyticAt_const.mul (J_analyticAt_interior x hx)
  have h2 : AnalyticOnNhd ℝ (fun x => 4 * xCritical + XR x) (Ico 0 y₀) :=
    fun x _ => analyticAt_const.add (XR_analyticAt x)
  apply critical_identity_impossible
  apply h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_Ico
    (show b ∈ Ico 0 y₀ from ⟨(max_lt_iff.mp hleft).1.le, hright⟩)
  filter_upwards [isOpen_Ioo.mem_nhds hI] with Y hY
  exact critical_identity_local ⟨(max_lt_iff.mp hY.1).1, hY.2⟩
    (hEq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hY))

/-- For any fixed marking count and every critical neighborhood, some
interior parameter makes the original and replacement models differ by at
least half the replacement value at every sufficiently large genus. -/
theorem jt_critical_replacement_nonuniform (p : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y ∈ Ioo 0 y₀, y₀ - Y < ε ∧ ∀ᶠ g : ℕ in atTop,
      1/2 ≤ |markedModel g p Y / jtCriticalMarkedModel g p Y - 1| := by
  obtain ⟨Y, hY, hnear, hne⟩ := critical_action_differs ε hε
  refine ⟨Y, hY, hnear, ?_⟩
  have hYi : Y ∈ Ico 0 y₀ := ⟨hY.1.le, hY.2⟩
  let c := Real.log (jtCriticalAction Y / Z Y)
  have hc : c ≠ 0 := by
    intro hz
    have he := congrArg Real.exp hz
    dsimp only [c] at he
    rw [Real.exp_log (div_pos (jtCriticalAction_pos Y hYi) (marked_Z_pos Y hYi)),
      Real.exp_zero, div_eq_one_iff_eq (marked_Z_pos Y hYi).ne'] at he
    exact hne he.symm
  have hp := abs_pos.mpr hc
  obtain ⟨G, hG⟩ := exists_nat_gt (1 / |c|)
  filter_upwards [eventually_ge_atTop G, eventually_ge_atTop 2] with g h g2
  have hcomp : G ≤ complexity g p := by unfold complexity; omega
  have hle : (G : ℝ) ≤ complexity g p := by exact_mod_cast hcomp
  have ht : 1 < |(complexity g p : ℝ) * c| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (div_lt_iff₀ hp).mp (hG.trans_le hle)
  have hm := markedModel_pos_parameter g p (by unfold Stable; omega) Y hYi
  have he := jt_marked_model_replacement_identity g p Y hYi
  have hn : jtCriticalMarkedModel g p Y ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at he
    exact hm.ne' he
  rw [he, mul_div_cancel_left₀ _ hn]
  change 1/2 ≤ |Real.exp ((complexity g p : ℝ) * c) - 1|
  rcases lt_abs.mp ht with hpos | hneg
  · apply le_trans _ (le_abs_self _)
    linarith [Real.add_one_le_exp ((complexity g p : ℝ) * c)]
  · apply le_trans _ (neg_le_abs _)
    have hb := Real.add_one_le_exp (-((complexity g p : ℝ) * c))
    rw [Real.exp_neg] at hb
    have h2 : 2 ≤ (Real.exp ((complexity g p : ℝ) * c))⁻¹ := by linarith
    rw [← one_div, le_div_iff₀ (Real.exp_pos _)] at h2
    linarith

end WP.Analysis
