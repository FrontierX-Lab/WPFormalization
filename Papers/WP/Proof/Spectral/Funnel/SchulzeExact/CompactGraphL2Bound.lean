import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Four bounded coefficients turn the graph function, graph companion,
and its two first derivatives into a uniformly bounded elliptic readout. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory InnerProductSpace

namespace WP.V5.Spectral.SchulzeExact

private theorem complex_norm_add_sq_le (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  calc
    _ ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ _ := by nlinarith only [sq_nonneg (‖a‖ - ‖b‖)]

private theorem complex_norm_four_sq_le (a b c d : ℂ) :
    ‖a + b + (c + d)‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + (‖c‖ ^ 2 + ‖d‖ ^ 2)) := by
  have h := complex_norm_add_sq_le (a + b) (c + d)
  have hab := complex_norm_add_sq_le a b
  have hcd := complex_norm_add_sq_le c d
  linarith only [h,hab,hcd]

theorem compact_graph_norm_sq_four_terms (M : ℝ) (a b c d u v u₁ u₂ : ℂ)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) (hd : ‖d‖ ≤ M) :
    ‖a * u + b * v + (c * u₁ + d * u₂)‖ ^ 2 ≤
      4 * M ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2)) := by
  have hMul (e w : ℂ) (he : ‖e‖ ≤ M) : ‖e * w‖ ^ 2 ≤ M ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he 2) (sq_nonneg _)
  calc
    _ ≤ 4 * (‖a * u‖ ^ 2 + ‖b * v‖ ^ 2 + (‖c * u₁‖ ^ 2 + ‖d * u₂‖ ^ 2)) :=
      complex_norm_four_sq_le _ _ _ _
    _ ≤ 4 * (M ^ 2 * ‖u‖ ^ 2 + M ^ 2 * ‖v‖ ^ 2 +
        (M ^ 2 * ‖u₁‖ ^ 2 + M ^ 2 * ‖u₂‖ ^ 2)) := by
      gcongr
      · exact hMul a u ha
      · exact hMul b v hb
      · exact hMul c u₁ hc
      · exact hMul d u₂ hd
    _ = _ := by ring

private theorem l2_toLp_integral_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : α → ℂ) (hu : MemLp u 2 μ) :
    ‖hu.toLp u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ,MeasureTheory.L2.inner_def]
  have h : (fun x => inner ℂ (hu.toLp u x) (hu.toLp u x)) =ᵐ[μ]
      fun x => ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx,inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow _ _).symm
  rw [integral_congr_ae h]
  change (∫ x, ((‖u x‖ ^ 2 : ℝ) : ℂ) ∂μ).re = _
  exact congrArg Complex.re (integral_ofReal (𝕜 := ℂ) (f := fun x => ‖u x‖ ^ 2))

/-- The actual first derivative estimate enters as a bound on the sum of
the two derivative energies, so no separate operator bounds are assumed. -/
theorem compact_graph_four_term_l2_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u v u₁ u₂ a b c d F : α → ℂ) (M A B D : ℝ)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hF : AEStronglyMeasurable F μ)
    (hAB : ‖hu.toLp u‖ ^ 2 ≤ A ∧ ‖hv.toLp v‖ ^ 2 ≤ B)
    (hDer : Integrable (fun x => ‖u₁ x‖ ^ 2 + ‖u₂ x‖ ^ 2) μ)
    (hD : (∫ x, ‖u₁ x‖ ^ 2 + ‖u₂ x‖ ^ 2 ∂μ) ≤ D)
    (hCoeffs : ∀ᵐ x ∂μ, ‖a x‖ ≤ M ∧ ‖b x‖ ≤ M ∧ ‖c x‖ ≤ M ∧ ‖d x‖ ≤ M)
    (hFormula : ∀ᵐ x ∂μ, F x = a x * u x + b x * v x + (c x * u₁ x + d x * u₂ x)) :
    ∃ h : MemLp F 2 μ, ‖h.toLp F‖ ^ 2 ≤ 4 * M ^ 2 * (A + B + D) := by
  let H (x : α) := ‖u x‖ ^ 2 + ‖v x‖ ^ 2 + (‖u₁ x‖ ^ 2 + ‖u₂ x‖ ^ 2)
  have hu' := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hv' := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hH : Integrable H μ := (hu'.add hv').add hDer
  have hDom : ∀ᵐ x ∂μ, ‖F x‖ ^ 2 ≤ 4 * M ^ 2 * H x := by
    filter_upwards [hCoeffs,hFormula] with x hC hx
    rw [hx]
    exact compact_graph_norm_sq_four_terms M _ _ _ _ _ _ _ _ hC.1 hC.2.1 hC.2.2.1 hC.2.2.2
  have hBound : Integrable (fun x => 4 * M ^ 2 * H x) μ := hH.const_mul _
  have hNorm : Integrable (fun x => ‖F x‖ ^ 2) μ := by
    apply hBound.mono (hF.norm.pow 2)
    filter_upwards [hDom] with x hx
    change ‖‖F x‖ ^ 2‖ ≤ ‖4 * M ^ 2 * H x‖
    rw [Real.norm_of_nonneg (sq_nonneg ‖F x‖)]
    exact hx.trans (le_abs_self _)
  have hF' := (memLp_two_iff_integrable_sq_norm hF).mpr hNorm
  refine ⟨hF',?_⟩
  calc
    _ = ∫ x, ‖F x‖ ^ 2 ∂μ := l2_toLp_integral_norm_sq F hF'
    _ ≤ ∫ x, 4 * M ^ 2 * H x ∂μ := integral_mono_ae hNorm hBound hDom
    _ = 4 * M ^ 2 * (‖hu.toLp u‖ ^ 2 + ‖hv.toLp v‖ ^ 2 +
        ∫ x, ‖u₁ x‖ ^ 2 + ‖u₂ x‖ ^ 2 ∂μ) := by
      rw [integral_const_mul]
      dsimp only [H]
      have hUV := integral_add hu' hv'
      have hSum := integral_add (hu'.add hv') hDer
      simp only [Pi.add_apply] at hUV hSum
      rw [hSum,hUV,← l2_toLp_integral_norm_sq u hu,← l2_toLp_integral_norm_sq v hv]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hAB.1 hAB.2) hD)
      (mul_nonneg (by norm_num) (sq_nonneg _))

end WP.V5.Spectral.SchulzeExact
