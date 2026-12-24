import Papers.WP.Proof.Spectral.Hecke.Definitions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A fixed cutoff derivative recovers the weighted physical tests in
(K.24) by integrating unweighted tests over the threshold. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeScalarProof

open WP.V5.Task2.CriticalMoving Set MeasureTheory Filter Real
open scoped Topology

def momentCutoffDerivative (χ : ℝ → ℝ) (p x : ℝ) : ℝ := x^(p+1)*deriv χ x

theorem moment_cutoff_derivative_eq_zero_of_lt (χ : ℝ → ℝ) (hχ : IsMomentCutoff χ)
    (p x : ℝ) (hx : x < 1/2) : momentCutoffDerivative χ p x = 0 := by
  have he : χ =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [gt_mem_nhds hx] with z hz
    exact hχ.2.2.1 z hz.le
  simp only [momentCutoffDerivative,he.deriv_eq,deriv_const,mul_zero]

theorem moment_cutoff_derivative_eq_zero_of_gt (χ : ℝ → ℝ) (hχ : IsMomentCutoff χ)
    (p x : ℝ) (hx : 1 < x) : momentCutoffDerivative χ p x = 0 := by
  have he : χ =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
    filter_upwards [lt_mem_nhds hx] with z hz
    exact hχ.2.2.2 z hz.le
  simp only [momentCutoffDerivative,he.deriv_eq,deriv_const,mul_zero]

theorem moment_cutoff_derivative_smooth (χ : ℝ → ℝ) (hχ : IsMomentCutoff χ) (p : ℝ) :
    ContDiff ℝ (⊤:ℕ∞) (momentCutoffDerivative χ p) := by
  have hD : ContDiff ℝ (⊤:ℕ∞) (deriv χ) := by
    change ContDiff ℝ (⊤:ℕ∞) (fun x => (fderiv ℝ χ x) (1:ℝ))
    exact (hχ.1.fderiv_right (by simp)).clm_apply contDiff_const
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : 0 < x
  · have hLog : ContDiffAt ℝ (⊤:ℕ∞) log x := Real.contDiffAt_log.mpr hx.ne'
    have hE : ContDiffAt ℝ (⊤:ℕ∞) (fun z : ℝ => z^(p+1)) x := by
      refine ((hLog.mul (contDiffAt_const (c:=p+1))).exp).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hx] with y hy
      exact rpow_def_of_pos hy _
    exact hE.mul hD.contDiffAt
  · refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
    have hx' : x < (1/2:ℝ) := (le_of_not_gt hx).trans_lt (by norm_num)
    filter_upwards [gt_mem_nhds hx'] with y hy
    exact moment_cutoff_derivative_eq_zero_of_lt χ hχ p y hy

theorem moment_cutoff_derivative_bounded (χ : ℝ → ℝ) (hχ : IsMomentCutoff χ) (p : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |momentCutoffDerivative χ p x| ≤ C := by
  have hS := moment_cutoff_derivative_smooth χ hχ p
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn (hS.continuous.abs.continuousOn (s:=Icc (1/2:ℝ) 1))).bddAbove
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro x
  by_cases h : x ∈ Icc (1/2:ℝ) 1
  · exact (hC ⟨x,h,rfl⟩).trans (le_max_left _ _)
  · have h' : x < 1/2 ∨ 1 < x := by
      by_cases hL : (1/2:ℝ) ≤ x
      · exact Or.inr (lt_of_not_ge (fun hR => h ⟨hL,hR⟩))
      · exact Or.inl (lt_of_not_ge hL)
    rcases h' with hx | hx
    · rw [moment_cutoff_derivative_eq_zero_of_lt χ hχ p x hx,abs_zero]
      exact zero_le_one.trans (le_max_right _ _)
    · rw [moment_cutoff_derivative_eq_zero_of_gt χ hχ p x hx,abs_zero]
      exact zero_le_one.trans (le_max_right _ _)

/-- The weighted physical cutoff equals the integral of one fixed (possibly
signed) scalar trace test over the ordinary unweighted thresholds. -/
theorem physical_moment_cutoff_eq_integral (χ : ℝ → ℝ) (hχ : IsMomentCutoff χ)
    (p d b : ℝ) (hd : 0 < d) (hd₄ : d ≤ 1/4) (hb : 0 < b) (hb₄ : b ≤ 1/4) :
    d^p*χ (d/b) = ∫ t in Ioc b (1/2:ℝ), t^(p-1)*momentCutoffDerivative χ p (d/t) := by
  have hb₂ : b ≤ 1/2 := hb₄.trans (by norm_num)
  have h₂ : χ (d/(1/2:ℝ)) = 0 := hχ.2.2.1 _ ((div_le_iff₀ (by norm_num : (0:ℝ) < 1/2)).mpr (by linarith))
  have hDer (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun t => -(d^p)*χ (d/t)) (t^(p-1)*momentCutoffDerivative χ p (d/t)) t := by
    have ht' : HasDerivAt (fun t : ℝ => d/t) ((-d)/t^2) t := by
      simpa only [zero_mul,mul_one,zero_sub,id_eq] using (hasDerivAt_const t d).fun_div (hasDerivAt_id t) ht.ne'
    have hC : DifferentiableAt ℝ χ (d/t) :=
      hχ.1.differentiable (by simp) _
    have h' := (hC.hasDerivAt.comp t ht').const_mul (-(d^p))
    have he : -(d^p)*(deriv χ (d/t)*((-d)/t^2)) =
        t^(p-1)*momentCutoffDerivative χ p (d/t) := by
      unfold momentCutoffDerivative
      rw [div_rpow hd.le ht.le,rpow_add hd,rpow_add ht,rpow_sub ht,rpow_one,rpow_one]
      rw [show t^p*t=t^(p+1) by rw [rpow_add ht,rpow_one]]
      have hTP : t^p ≠ 0 := (rpow_pos_of_pos ht _).ne'
      rw [rpow_add ht,rpow_one]
      field_simp [ht.ne',hTP]
    rw [← he]
    exact h'
  have hF : ContinuousOn (fun t : ℝ => t^(p-1)*momentCutoffDerivative χ p (d/t)) (Icc b (1/2:ℝ)) := by
    have hPos (t : ℝ) (ht : t ∈ Icc b (1/2:ℝ)) : 0 < t := hb.trans_le ht.1
    have hA : ContinuousOn (fun t : ℝ => t^(p-1)) (Icc b (1/2:ℝ)) :=
      continuousOn_id.rpow_const (fun t ht => Or.inl (hPos t ht).ne')
    have hQ : ContinuousOn (fun t : ℝ => d/t) (Icc b (1/2:ℝ)) :=
      continuousOn_const.div continuousOn_id (fun t ht => (hPos t ht).ne')
    have hB : ContinuousOn (fun t : ℝ => (d/t)^(p+1)) (Icc b (1/2:ℝ)) :=
      hQ.rpow_const (fun t ht => Or.inl (div_pos hd (hPos t ht)).ne')
    have hC : Continuous (deriv χ) := hχ.1.continuous_deriv (by simp)
    exact hA.mul (hB.mul (hC.comp_continuousOn hQ))
  rw [← intervalIntegral.integral_of_le hb₂,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(d^p)*χ (d/t))
      (fun t ht => hDer t (hb.trans_le ((uIcc_of_le hb₂ ▸ ht).1)))
      ((uIcc_of_le hb₂).symm ▸ hF).intervalIntegrable,h₂,mul_zero]
  ring

end WP.V5.Spectral.HeckeScalarProof
