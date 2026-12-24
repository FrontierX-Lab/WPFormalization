import Papers.WP.Proof.Spectral.Hecke.Scalar.EdgeProfileComparability
import Papers.WP.Proof.Spectral.Hecke.Scalar.TailInverse
import Papers.WP.Proof.Spectral.ActualMovingTests.BoundedTest
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The physical moving profile limit in (K.4)–(K.5). Both the compact
and eventual-constant test cases use the same integrable dominating function. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.HeckeScalarProof

open Set Filter Real MeasureTheory
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeProfileProof WP.V5.Spectral.HeckeTailMomentProof
open scoped _root_.Topology ENNReal

private theorem moving_profile_change_scale (φ : ℝ → ℝ) (c : ℝ) (hc : 0 < c) :
    c^2*(∫ y in Ioi (0:ℝ), φ (edgeProfile y/c^2)) =
      ∫ z in Ioi (0:ℝ), φ (edgeProfile (z/c^2)/c^2) := by
  have hc₂ := sq_pos_of_pos hc
  let f (z : ℝ) := z/c^2
  have hImage : f '' Ioi 0 = Ioi 0 := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact div_pos hx hc₂
    · intro hz
      refine ⟨z*c^2,mul_pos hz hc₂,?_⟩
      exact mul_div_cancel_right₀ z hc₂.ne'
  have hDeriv (z : ℝ) (_hz : z ∈ Ioi (0:ℝ)) : HasDerivWithinAt f (1/c^2) (Ioi 0) z :=
    ((hasDerivAt_id z).div_const (c^2)).hasDerivWithinAt
  have hInj : InjOn f (Ioi 0) := fun x _ y _ h => (div_left_inj' hc₂.ne').mp h
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hDeriv hInj
    (fun y => φ (edgeProfile y/c^2))
  rw [hImage] at h
  simp only [abs_of_pos (one_div_pos.mpr hc₂),smul_eq_mul,integral_const_mul] at h
  rw [h]
  field_simp
  rfl

/-- Exact weak profile scaling with the source (x^{-2}) density. No
spectral or trace law enters this limit. -/
theorem actual_moving_profile_test_limit (φ : ℝ → ℝ) (hφ : ContinuousOn φ (Ici 0))
    (a : ℝ) (ha : 0 < a) (hGap : ∀ t : ℝ, 0 ≤ t → t < a → φ t = 0)
    (hTail : HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T ≤ t → φ t = V)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) (hPos : ∀ᶠ g in atTop, 0 < c g) :
    Tendsto (fun g => c g^2*(∫ y in Ioi (0:ℝ), φ (edgeProfile y/c g^2))) atTop
      (𝓝 (∫ x in Ioi (0:ℝ), φ x/x^2)) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (g : ℕ) (z : ℝ) := φ (edgeProfile (z/c g^2)/c g^2)
  let G (z : ℝ) := φ z⁻¹
  obtain ⟨B,hB,hBnd⟩ := WP.V5.Spectral.ActualMovingTests.positive_test_bounded φ hφ hTail
  obtain ⟨C,hC,hProfile⟩ := actual_edge_profile_majorant
  let r := C/a
  let bnd : ℝ → ℝ := (Icc 0 r).indicator (fun _ => B)
  have hMeas : ∀ᶠ g in atTop, AEStronglyMeasurable (F g) μ := by
    filter_upwards [hPos] with g hc₀
    have hc₂ := sq_pos_of_pos hc₀
    have hY : MapsTo (fun z : ℝ => z/c g^2) (Ioi 0) (Ici 0) := fun z hz => div_nonneg hz.le hc₂.le
    have hInner : ContinuousOn (fun z : ℝ => edgeProfile (z/c g^2)/c g^2) (Ioi 0) :=
      (edgeProfile_continuousOn.comp (continuous_id.div_const _).continuousOn hY).div_const _
    have hNonneg : MapsTo (fun z => edgeProfile (z/c g^2)/c g^2) (Ioi 0) (Ici 0) :=
      fun z hz => div_nonneg (edgeProfile_bounds _ (hY hz)).1.le hc₂.le
    exact (hφ.comp hInner hNonneg).aestronglyMeasurable measurableSet_Ioi
  have hbnd : Integrable bnd μ := by
    have h : Integrable bnd volume := (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (show volume (Icc (0:ℝ) r) ≠ ⊤ from measure_Icc_lt_top.ne))
    exact h.mono_measure Measure.restrict_le_self
  have hDom : ∀ᶠ g in atTop, ∀ᵐ z ∂μ, ‖F g z‖ ≤ bnd z := by
    filter_upwards [hPos] with g hc₀
    have hc₂ := sq_pos_of_pos hc₀
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
    have hz' : 0 < z := hz
    have hy := div_pos hz' hc₂
    have hNonneg : 0 ≤ edgeProfile (z/c g^2)/c g^2 := div_nonneg (edgeProfile_bounds _ hy.le).1.le hc₂.le
    by_cases hzr : z ≤ r
    · rw [show bnd z = B from indicator_of_mem (show z ∈ Icc (0:ℝ) r from ⟨hz'.le,hzr⟩) (fun _ => B),Real.norm_eq_abs]
      exact hBnd _ hNonneg
    · have hUpper := div_le_div_of_nonneg_right (hProfile (z/c g^2) hy.le) hc₂.le
      have hEq : (C/(1+z/c g^2))/c g^2 = C/(c g^2+z) := by
        field_simp [hc₂.ne',(add_pos hc₂ hz').ne']
      rw [hEq] at hUpper
      have hSmall : edgeProfile (z/c g^2)/c g^2 < a := hUpper.trans_lt (by
        apply (div_lt_iff₀ (add_pos hc₂ hz')).mpr
        have hh := (div_lt_iff₀ ha).mp (lt_of_not_ge hzr)
        nlinarith only [hh,mul_pos ha hc₂])
      rw [show F g z = 0 from hGap _ hNonneg hSmall,norm_zero]
      exact indicator_nonneg (fun _ _ => hB.le) _
  have hSq : Tendsto (fun g => c g^2) atTop (𝓝[>] 0) := by
    have h := hc.pow 2
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h
      (hPos.mono (fun _ hg => sq_pos_of_pos hg))
  have hPoint : ∀ᵐ z ∂μ, Tendsto (fun g => F g z) atTop (𝓝 (G z)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
    have hz' : 0 < z := hz
    have hY : Tendsto (fun g => z/c g^2) atTop atTop := by
      simpa only [Function.comp_def,div_eq_mul_inv] using
        ((tendsto_const_mul_atTop_of_pos hz').2 (tendsto_inv_nhdsGT_zero.comp hSq))
    have hRatio : Tendsto (fun g => edgeProfile (z/c g^2)/c g^2) atTop (𝓝 z⁻¹) := by
      have h := (actual_edge_profile_leading_limit.comp hY).div_const z
      rw [one_div] at h
      apply h.congr'
      filter_upwards [hPos] with g hc₀
      dsimp only [Function.comp_apply]
      field_simp [hz'.ne',(sq_pos_of_pos hc₀).ne']
    have hφC := hφ.continuousAt (Ici_mem_nhds (inv_pos.mpr hz'))
    exact hφC.tendsto.comp hRatio
  have hLim := tendsto_integral_filter_of_dominated_convergence bnd hMeas hDom hbnd hPoint
  have hInv : (∫ z in Ioi (0:ℝ), G z) = ∫ x in Ioi (0:ℝ), φ x/x^2 := by
    have h := integral_comp_rpow_Ioi G (p:=(-1:ℝ)) (by norm_num)
    refine h.symm.trans (setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_))
    have hx' : 0 < x := hx
    change (|(-1:ℝ)| *x^((-1:ℝ)-1))*φ ((x^(-1:ℝ))⁻¹) = φ x/x^2
    rw [show (-1:ℝ)-1 = -((2:ℕ):ℝ) by norm_num,rpow_neg hx'.le,rpow_natCast,rpow_neg_one,inv_inv]
    simp [div_eq_mul_inv,mul_comm]
  change Tendsto (fun g => ∫ z in Ioi (0:ℝ), F g z) atTop (𝓝 (∫ z in Ioi (0:ℝ), G z)) at hLim
  rw [hInv] at hLim
  apply hLim.congr'
  filter_upwards [hPos] with g hc₀
  exact (moving_profile_change_scale φ _ hc₀).symm

end WP.V5.Spectral.HeckeScalarProof
