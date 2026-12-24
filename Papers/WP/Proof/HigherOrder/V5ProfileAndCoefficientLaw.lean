import Papers.WP.Proof.Analysis.VolumeProfileRegular
import Papers.WP.Proof.Volumes.MarkedGeneratingPositivity

/-! Actual zero-parameter profiles and normalization of the original
coefficient masses. No probability-law or comparison interface is assumed. -/
noncomputable section
namespace WP.V5.Stage1.EasyNumerical
open WP Set Filter
open scoped Topology

theorem parameter_profile_zero_values_proved :
    Real.pi^2/(4*Delta 0) = 1 ∧
    (if (0:ℝ) = 0 then 4*Real.pi^2 else density 0*Real.pi^2/XR 0) = 4*Real.pi^2 ∧
    Tendsto (fun Y : ℝ => Real.pi^2/(4*Delta Y)) (𝓝[>] (0:ℝ)) (𝓝 1) ∧
    Tendsto (fun Y : ℝ => if Y = 0 then 4*Real.pi^2 else density Y*Real.pi^2/XR Y)
      (𝓝[>] (0:ℝ)) (𝓝 (4*Real.pi^2)) := by
  have h0 : (0:ℝ) ∈ Ico 0 y₀ := ⟨le_rfl,y₀_pos⟩
  have hD : Delta 0 = Real.pi^2/4 := by simp only [Delta,T_zero_value,sub_zero]
  have hB0 : Real.pi^2/(4*Delta 0) = 1 := by
    rw [hD]
    field_simp [Real.pi_ne_zero]
  have hDelta : ContinuousAt Delta 0 :=
    (Analysis.T_analyticAt_interior 0 h0).continuousAt.sub continuousAt_id
  have hB : ContinuousAt (fun Y : ℝ => Real.pi^2/(4*Delta Y)) 0 :=
    continuousAt_const.div (continuousAt_const.mul hDelta) (by rw [hD]; positivity)
  have hC : ContinuousAt (fun Y : ℝ => 2*Real.pi^2/(J Y-XR Y)) 0 :=
    continuousAt_const.div
      ((Analysis.J_analyticAt_interior 0 h0).continuousAt.sub XR_continuous.continuousAt)
      (by rw [J_zero_value,XR_zero]; norm_num)
  refine ⟨hB0,by simp,?_,?_⟩
  · simpa only [hB0] using hB.tendsto.mono_left nhdsWithin_le_nhds
  · have ht : Tendsto (fun Y : ℝ => 2*Real.pi^2/(J Y-XR Y))
        (𝓝[>] (0:ℝ)) (𝓝 (4*Real.pi^2)) := by
      have heval : 2*Real.pi^2/(J 0-XR 0) = 4*Real.pi^2 := by
        rw [J_zero_value,XR_zero]
        ring
      simpa only [heval] using hC.tendsto.mono_left nhdsWithin_le_nhds
    apply ht.congr'
    filter_upwards [(eventually_lt_nhds y₀_pos).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with Y hYtop hYpos
    have hY : Y ∈ Ico 0 y₀ := ⟨hYpos.le,hYtop⟩
    have hx : 0 < XR Y := by
      simpa only [XR_zero] using XR_strictMonoOn y₀_pos.le hYtop.le hYpos
    rw [ite_eq_right (ne_of_gt hYpos),Analysis.density_J_formula_on_domain Y
      (Analysis.stationaryParameterDomain_contains Y hY)]
    field_simp [hx.ne',(Analysis.J_sub_XR_pos_interior Y hY).ne']

theorem coefficient_law_proved (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical) :
    (∀ k, 0 ≤ cuspMass P g p k x) ∧ HasSum (fun k => cuspMass P g p k x) 1 := by
  have hpos := markedF_positive_cusp_weight P g p hp hs x ⟨hx.1.le,hx.2⟩
  constructor
  · intro k
    exact div_nonneg (mul_nonneg (marked_generating_nonnegative_coefficients P g p hp hs k).1
      (pow_nonneg hx.1.le _)) hpos.le
  · have hsum := Complex.reCLM.hasSum
      (marked_generating_hasSum P g p (x:ℂ)
        (by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1] using hx.2))
    have hsreal : HasSum
        (fun k => realCoeff (iteratedDeriv p (Phi P g)) k*x^k) (markedF P g p x) := by
      simpa only [Complex.reCLM_apply,Complex.mul_re,←Complex.ofReal_pow,
        Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,realCoeff,markedF] using hsum
    simpa only [cuspMass,div_self hpos.ne'] using hsreal.div_const (markedF P g p x)

end WP.V5.Stage1.EasyNumerical
