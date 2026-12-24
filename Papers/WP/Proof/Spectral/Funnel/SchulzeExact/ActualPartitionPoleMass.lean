import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.L2CompactParameterContinuity
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalPantsSpectralPolynomial
import Mathlib.Analysis.Calculus.LogDeriv

/-! The original squared physical partition counts the full actual pole
projection once, and its normalized small polynomial has the same pole. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory WP.V5.Spectral.ModelZeta
open scoped BigOperators NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving.Next

private theorem norm_L2_sq_of_representative {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (v : Lp ℂ 2 μ) (f : Y → ℂ) (hf : ⇑v =ᵐ[μ] f) :
    ‖v‖ ^ 2 = ∫ q, ‖f q‖ ^ 2 ∂μ := by
  simpa only [sub_zero] using norm_L2_sub_sq_eq_integral v 0 f (fun _ => 0) hf (Lp.coeFn_zero ℂ 2 μ)

/-- Each square of the actual physical localization weights the norm
of the same original L² section, and the finite sum is the original norm. -/
theorem actual_L2_square_partition_mass {Y ι : Type*} [MeasurableSpace Y] [Fintype ι]
    (μ : Measure Y) (u : Lp ℂ 2 μ) (χ : ι → Y → ℝ) (v : ι → Lp ℂ 2 μ)
    (hV : ∀ i, (v i : Y → ℂ) =ᵐ[μ] fun q => (χ i q : ℂ) * u q)
    (hSq : ∀ᵐ q ∂μ, (∑ i, χ i q ^ 2) = 1) : ∑ i, ‖v i‖ ^ 2 = ‖u‖ ^ 2 := by
  let G (i : ι) (q : Y) := ‖(χ i q : ℂ) * u q‖ ^ 2
  have hInt (i : ι) : Integrable (G i) μ := by
    have hI := (Lp.memLp (v i)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    apply hI.congr
    filter_upwards [hV i] with q hq
    simp only [G,hq]
  have hSumPoint (q : Y) (hq : (∑ i, χ i q ^ 2) = 1) : (∑ i, G i q) = ‖u q‖ ^ 2 := by
    simp only [G,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [← Finset.sum_mul,hq,one_mul]
  calc
    _ = ∑ i, ∫ q, G i q ∂μ := Finset.sum_congr rfl (fun i _ =>
      norm_L2_sq_of_representative μ (v i) _ (hV i))
    _ = ∫ q, ∑ i, G i q ∂μ := (integral_finsetSum _ (fun _ _ => hInt _)).symm
    _ = ∫ q, ‖u q‖ ^ 2 ∂μ := integral_congr_ae (hSq.mono hSumPoint)
    _ = _ := (norm_L2_sq_of_representative μ u u Filter.EventuallyEq.rfl).symm

/-- The actual full small polynomial divided by the spectral derivative
factor contributes exactly one copy of the genuine resolvent pole. -/
theorem actual_full_small_normalized_logDeriv_eq_pole (F : NormalSourceFamily)
    (s : ℝ≥0) (z : ℂ) (hz : 1 / 2 < z.re) :
    logDeriv (fullSmallSpectralPolynomial F s) z / (2 * z - 1) =
      ((modelEnergy s.val : ℂ) - z * (1 - z))⁻¹ := by
  have hP : fullSmallSpectralPolynomial F s =
      fun z : ℂ => (modelEnergy s.val : ℂ) - z * (1 - z) :=
    funext ((actual_normal_full_small_spectral_data F).2 s)
  rw [hP,logDeriv_apply]
  have hD : HasDerivAt (fun z : ℂ => (modelEnergy s.val : ℂ) - z * (1 - z)) (2 * z - 1) z := by
    have h := (hasDerivAt_const z (modelEnergy s.val : ℂ)).sub
      ((hasDerivAt_id z).mul ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)))
    change HasDerivAt (fun w : ℂ => (modelEnergy s.val : ℂ) - w * (1 - w))
      (0 - (1 * (1 - z) + z * (0 - 1))) z at h
    convert h using 1
    ring
  rw [hD.deriv]
  have hNonzero : 2 * z - 1 ≠ 0 := by
    intro h
    have hRe := congrArg Complex.re h
    norm_num [Complex.sub_re,Complex.mul_re] at hRe
    linarith
  let d := 2 * z - 1
  let d₀ := (modelEnergy s.val : ℂ) - z * (1 - z)
  change d / d₀ / d = d₀⁻¹
  calc
    _ = (d * d⁻¹) * d₀⁻¹ := by simp only [div_eq_mul_inv]; ring
    _ = _ := by rw [mul_inv_cancel₀ hNonzero,one_mul]

end WP.V5.Spectral.SchulzeExact
