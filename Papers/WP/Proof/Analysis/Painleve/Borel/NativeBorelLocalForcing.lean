import Papers.WP.Proof.Analysis.Painleve.Borel.NativeBorelDifferential
import Papers.WP.Proof.Analysis.Painleve.Borel.ComplexSegmentLocalization

/-! The middle of the actual quadratic convolution is holomorphic through
p=1. This supplies the analytic forcing for local regular-singular analysis. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory
open WP.External.PainleveAnalytic

lemma half_add_small_mem_unitBall {p c : ℂ} (hp : ‖p - 1‖ < (1 / 4 : ℝ))
    (hc : ‖c‖ ≤ 1) : (1 / 2 : ℂ) + c * (p - 1) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right]
  calc
    ‖(1 / 2 : ℂ) + c * (p - 1)‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖c‖ * ‖p - 1‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ (1 / 2 : ℝ) + ‖p - 1‖ := by
      norm_num only [norm_div, norm_one, Complex.norm_two]
      exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) hc) _
    _ < 1 := by linarith

/-- The original center integral, with both arguments uniformly inside the
already constructed unit disk. -/
def nativeBorelCentralTerm (p : ℂ) : ℂ :=
  (1 - p) * ∫ t : ℝ in 0..1,
    slitBorelH ((1 / 2 : ℂ) + (1 - (t : ℂ)) * (p - 1)) *
    slitBorelH ((1 / 2 : ℂ) + (t : ℂ) * (p - 1))

lemma nativeBorelCentralTerm_eq_segment (p : ℂ) :
    nativeBorelCentralTerm p = complexSegmentIntegral
      (fun s => slitBorelH (p - s) * slitBorelH s) (p - 1 / 2) (1 / 2) := by
  unfold nativeBorelCentralTerm complexSegmentIntegral
  rw [show (1 / 2 : ℂ) - (p - 1 / 2) = 1 - p by ring]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [show p - (p - 1 / 2 + (t : ℂ) * (1 - p)) =
    (1 / 2 : ℂ) + (t : ℂ) * (p - 1) by ring,
    show p - 1 / 2 + (t : ℂ) * (1 - p) =
      (1 / 2 : ℂ) + (1 - (t : ℂ)) * (p - 1) by ring]
  exact mul_comm _ _

/-- This is analyticity on the entire disk around the singular point, including
p=1 and both banks of the cut. It does not assume a local form for H. -/
theorem nativeBorelCentralTerm_analytic :
    AnalyticOnNhd ℂ nativeBorelCentralTerm (ball (1 : ℂ) (1 / 4)) := by
  let U : Set ℂ := ball 1 (1 / 4)
  let A : ℂ × ℝ → ℂ := fun x => (1 / 2 : ℂ) + (1 - (x.2 : ℂ)) * (x.1 - 1)
  let B : ℂ × ℝ → ℂ := fun x => (1 / 2 : ℂ) + (x.2 : ℂ) * (x.1 - 1)
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hB : Continuous B := by dsimp [B]; fun_prop
  have hAmem : MapsTo A (U ×ˢ Icc (0 : ℝ) 1) borelSlit := by
    intro x hx
    apply unit_ball_subset_borelSlit
    apply half_add_small_mem_unitBall (by simpa [U, mem_ball, dist_eq_norm] using hx.1)
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.2.2)]
    linarith [hx.2.1]
  have hBmem : MapsTo B (U ×ˢ Icc (0 : ℝ) 1) borelSlit := by
    intro x hx
    apply unit_ball_subset_borelSlit
    apply half_add_small_mem_unitBall (by simpa [U, mem_ball, dist_eq_norm] using hx.1)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.2.1]
    exact hx.2.2
  let F : ℂ → ℝ → ℂ := fun p t => slitBorelH (A (p, t)) * slitBorelH (B (p, t))
  let D : ℂ → ℝ → ℂ := fun p t =>
    deriv slitBorelH (A (p, t)) * (1 - (t : ℂ)) * slitBorelH (B (p, t)) +
      slitBorelH (A (p, t)) * (deriv slitBorelH (B (p, t)) * (t : ℂ))
  have hF : ContinuousOn (fun x : ℂ × ℝ => F x.1 x.2) (U ×ˢ Icc 0 1) :=
    (slitBorelH_analytic.continuousOn.comp hA.continuousOn hAmem).mul
      (slitBorelH_analytic.continuousOn.comp hB.continuousOn hBmem)
  have hD : ContinuousOn (fun x : ℂ × ℝ => D x.1 x.2) (U ×ˢ Icc 0 1) := by
    exact (((slitBorelH_analytic.deriv.continuousOn.comp hA.continuousOn hAmem).mul
      (by fun_prop)).mul
        (slitBorelH_analytic.continuousOn.comp hB.continuousOn hBmem)).add
      ((slitBorelH_analytic.continuousOn.comp hA.continuousOn hAmem).mul
        ((slitBorelH_analytic.deriv.continuousOn.comp hB.continuousOn hBmem).mul
          (by fun_prop)))
  have hd (p : ℂ) (hp : p ∈ U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun z => F z t) (D p t) p := by
    have ha := ((slitBorelH_analytic _ (hAmem (x := (p, t)) ⟨hp, ht⟩)).differentiableAt.hasDerivAt).comp p
      ((((hasDerivAt_id p).sub_const 1).const_mul (1 - (t : ℂ))).const_add (1 / 2 : ℂ))
    have hb := ((slitBorelH_analytic _ (hBmem (x := (p, t)) ⟨hp, ht⟩)).differentiableAt.hasDerivAt).comp p
      ((((hasDerivAt_id p).sub_const 1).const_mul (t : ℂ)).const_add (1 / 2 : ℂ))
    convert ha.mul hb using 1
    · funext z
      rfl
    · dsimp only [F, D, A, B, Function.comp_def, id_eq]
      ring
  have hI : DifferentiableOn ℂ (fun p => ∫ t : ℝ in 0..1, F p t) U := by
    intro p hp
    exact (hasDerivAt_unitInterval_integral_of_continuousOn isOpen_ball hF hD hd hp).differentiableAt.differentiableWithinAt
  exact (analyticOnNhd_const.sub analyticOnNhd_id).mul (hI.analyticOnNhd isOpen_ball)

end WP.Analysis.PainleveBorel
