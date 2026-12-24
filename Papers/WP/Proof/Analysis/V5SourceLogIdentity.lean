import Papers.WP.Proof.Analysis.V5SourceLogKernel

noncomputable section
namespace WP.Analysis.V5
open Set MeasureTheory

lemma one_add_segment_mem_slitPlane (z : ℂ) (hz : ‖z‖ < 1)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 1+(t:ℂ)*z ∈ Complex.slitPlane := by
  have htN : ‖(t:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2
  have hnorm : ‖(t:ℂ)*z‖ < 1 :=
    ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right htN (norm_nonneg _)).trans_eq (one_mul _))).trans_lt hz
  apply Or.inl
  simp only [Complex.add_re,Complex.one_re]
  linarith [Complex.abs_re_le_norm ((t:ℂ)*z),neg_le_abs (((t:ℂ)*z).re)]

lemma sourceLogKernel_identity (z : ℂ) (hz : ‖z‖ < 1) :
    Complex.log (1+z)-z = z^2*sourceLogKernel z := by
  let F : ℝ → ℂ := fun t => Complex.log (1+(t:ℂ)*z)-(t:ℂ)*z
  let dF : ℝ → ℂ := fun t => z^2*(-(t:ℂ)/(1+(t:ℂ)*z))
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt F (dF t) t := by
    have ht' : t ∈ Icc (0:ℝ) 1 := by simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
    have hplane := one_add_segment_mem_slitPlane z hz t ht'
    have hden : 1+(t:ℂ)*z ≠ 0 := Complex.slitPlane_ne_zero hplane
    have he := (((hasDerivAt_const (t:ℂ) (1:ℂ)).add
      ((hasDerivAt_id (t:ℂ)).mul_const z)).clog hplane).sub
      ((hasDerivAt_id (t:ℂ)).mul_const z)
    have hc : HasDerivAt (fun w : ℂ => Complex.log (1+w*z)-w*z) (dF t) (t:ℂ) := by
      have hvalue : dF t = z/(1+(t:ℂ)*z)-z := by
        apply mul_right_cancel₀ hden
        dsimp [dF]
        rw [mul_assoc,div_mul_cancel₀ _ hden,sub_mul,div_mul_cancel₀ _ hden]
        ring
      rw [hvalue]
      simpa only [Pi.sub_def,Pi.add_apply,id_eq,zero_add,one_mul] using he
    exact hc.comp_ofReal
  have hden (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : 1+(t:ℂ)*z ≠ 0 :=
    Complex.slitPlane_ne_zero (one_add_segment_mem_slitPlane z hz t (by simpa using ht))
  have hc : ContinuousOn dF (uIcc (0:ℝ) 1) := by
    exact continuousOn_const.mul
      (Complex.continuous_ofReal.neg.continuousOn.div
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn hden)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at he
  simpa [F,sourceLogKernel] using he.symm

end WP.Analysis.V5
