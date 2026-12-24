import Papers.WP.Proof.Analysis.Cohomology.ParametricCompactIntegral

noncomputable section
namespace WP.Analysis.CompactPlanePrimitive
open MeasureTheory Set
open scoped ContDiff
universe u
variable {H E : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_intervalIntegral_fixed (f : H × ℝ → E) (hf : ContDiff ℝ ∞ f) (a b : ℝ) :
    ContDiff ℝ ∞ (fun y => ∫ t in a..b, f (y,t)) := by
  by_cases hab : a ≤ b
  · simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact contDiff_infty_setIntegral_compact f hf isCompact_Icc
  · have hba : b ≤ a := (not_le.mp hab).le
    simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_of_le hba,
      ← integral_Icc_eq_integral_Ioc]
    exact (contDiff_infty_setIntegral_compact f hf isCompact_Icc).neg

/-- Smooth dependence of the true integral on a moving upper endpoint, proved
by the actual affine change of variable on the fixed interval [0,1]. -/
theorem contDiff_intervalIntegral_upper (f : H × ℝ → E) (hf : ContDiff ℝ ∞ f)
    (b : H → ℝ) (hb : ContDiff ℝ ∞ b) (a : ℝ) :
    ContDiff ℝ ∞ (fun y => ∫ t in a..b y, f (y,t)) := by
  let g : H × ℝ → E := fun p => f (p.1, (b p.1-a)*p.2+a)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_fst.prodMk
    (((hb.comp contDiff_fst).sub contDiff_const).mul contDiff_snd |>.add contDiff_const))
  have he (y : H) : (∫ t in a..b y, f (y,t)) =
      (b y-a) • ∫ t in (0:ℝ)..1, g (y,t) := by
    simpa [g] using (intervalIntegral.smul_integral_comp_mul_add
      (fun t => f (y,t)) (a := (0:ℝ)) (b := 1) (b y-a) a).symm
  simp_rw [he]
  exact (hb.sub contDiff_const).smul (contDiff_intervalIntegral_fixed g hg 0 1)

end WP.Analysis.CompactPlanePrimitive
