import Mathlib

/-! A differentiable coefficient vanishing at zero cancels an inverse square-root singularity
along the positive real axis. This is a generic bound on actual functions. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Filter
open scoped Topology ComplexOrder

lemma vanishingRadical_inv_sqrt_mul_real {x : ℝ} (hx : 0 < x) :
    (Complex.sqrt (x : ℂ))⁻¹ * (x : ℂ) = (Real.sqrt x : ℂ) := by
  have hs : Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
    simpa only [Complex.ofReal_re] using Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hx.le)
  have hsq : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hx.le
  have hn : (Real.sqrt x : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hx).ne'
  calc
    (Complex.sqrt (x : ℂ))⁻¹ * (x : ℂ) =
        (Real.sqrt x : ℂ)⁻¹ * ((Real.sqrt x : ℂ) * (Real.sqrt x : ℂ)) := by rw [hs, hsq]
    _ = (Real.sqrt x : ℂ) := inv_mul_cancel_left₀ hn _

/-- Vanishing of the differentiable coefficient gives an actual uniform bound on the positive
real axis near zero, even after multiplication by the inverse complex square root. -/
theorem vanishingRadical_eventually_bounded {C β : ℂ → ℂ}
    (hC : DifferentiableAt ℂ C 0) (hβ : ContinuousAt β 0) (hC0 : C 0 = 0) :
    ∃ M : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, 0 < x → x < ε →
      ‖(Complex.sqrt (x : ℂ))⁻¹ * C (x : ℂ) + β (x : ℂ)‖ ≤ M := by
  have hd : ContinuousAt (dslope C 0) 0 := continuousAt_dslope_same.mpr hC
  have hdBound : ∀ᶠ z in 𝓝 (0 : ℂ), ‖dslope C 0 z‖ < ‖dslope C 0 0‖ + 1 :=
    hd.norm.eventually_lt continuousAt_const (by linarith)
  have hβBound : ∀ᶠ z in 𝓝 (0 : ℂ), ‖β z‖ < ‖β 0‖ + 1 :=
    hβ.norm.eventually_lt continuousAt_const (by linarith)
  obtain ⟨ε, hε, hbound⟩ := Metric.eventually_nhds_iff.mp (hdBound.and hβBound)
  refine ⟨(‖dslope C 0 0‖ + 1) + (‖β 0‖ + 1), min ε 1,
    lt_min hε zero_lt_one, ?_⟩
  intro x hx hxε
  have hxnear : dist (x : ℂ) 0 < ε := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    exact hxε.trans_le (min_le_left _ _)
  have hxone : x ≤ 1 := hxε.le.trans (min_le_right _ _)
  have hb := hbound hxnear
  have hfactor : C (x : ℂ) = (x : ℂ) * dslope C 0 (x : ℂ) := by
    simpa only [sub_zero, smul_eq_mul] using (sub_smul_dslope_of_zero hC0 (x : ℂ)).symm
  have hterm : ‖(Complex.sqrt (x : ℂ))⁻¹ * C (x : ℂ)‖ ≤ ‖dslope C 0 (x : ℂ)‖ := by
    rw [hfactor, ← mul_assoc, vanishingRadical_inv_sqrt_mul_real hx, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr hxone)
  exact (norm_add_le _ _).trans (add_le_add (hterm.trans hb.1.le) hb.2.le)

end WP.Analysis.PainleveBorel
