import Papers.WP.Proof.Analysis.Painleve.CCH.NativeBorelUnbounded

/-! Signs of the same actual native Borel function on the interval before its
first positive singularity. No singular-form or lateral-jump premise is used. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set

/-- The actual continuation agrees with its real rational series on `(0,1)`. -/
theorem slitBorelH_im_eq_zero_real {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (slitBorelH (x : ℂ)).im = 0 := by
  have hn : ‖(x : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1] using hx.2
  rw [slitBorelH_eq_H hn]
  have hs := Complex.hasSum_im (H_hasSum hn)
  have hz : HasSum (fun n : ℕ => ((coefficient n : ℂ) * (x : ℂ) ^ n).im) 0 := by
    simpa only [← Complex.ofReal_pow, Complex.mul_im, Complex.ratCast_im,
      Complex.ofReal_im, mul_zero, zero_mul, add_zero] using
      (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
  exact hs.unique hz

/-- The nonzero negative coefficient of degree three makes the actual Borel
function strictly negative before its first positive singularity. -/
theorem slitBorelH_re_neg_real {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (slitBorelH (x : ℂ)).re < 0 := by
  have hs := nativeBorel_real_hasSum hx
  have hle := sum_le_hasSum ({3} : Finset ℕ)
    (fun n _ => mul_nonneg (norm_nonneg (coefficient n : ℂ)) (pow_nonneg hx.1.le n)) hs
  simp only [Finset.sum_singleton] at hle
  have hc : ‖(coefficient 3 : ℂ)‖ > 0 := by
    rw [coefficient_initial.2.2]
    norm_num
  have hp : 0 < ‖(coefficient 3 : ℂ)‖ * x ^ 3 := mul_pos hc (pow_pos hx.1 3)
  linarith

end WP.Analysis.PainleveBorel
