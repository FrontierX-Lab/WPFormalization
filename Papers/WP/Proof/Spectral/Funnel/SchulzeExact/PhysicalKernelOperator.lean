import Papers.WP.Proof.Analysis.Painleve.GIKM.ProductBoundContourKernel
import Mathlib.MeasureTheory.Integral.Prod

/-! A separated original Green kernel with its physical product envelope
satisfies the actual Hilbert–Schmidt row conditions. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory

namespace WP.V5.Spectral.SchulzeExact

open WP.Analysis.PainleveCauchyActual

/-- The original periodized kernel uses the existing product-bound
Bochner operator on the true end and transition measures. -/
theorem exists_physical_product_kernel_operator {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (K : X × Y → ℂ) (hK : Measurable K)
    (u : X → ℝ) (v : Y → ℝ) (hu : MemLp u 2 μ) (hv : MemLp v 2 ν)
    (hB : ∀ x y, ‖K (x, y)‖ ≤ ‖u x‖ * ‖v y‖) :
    MemLp K 2 (μ.prod ν) ∧ (∀ x, MemLp (fun y => star (K (x,y))) 2 ν) ∧
      ∃ A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ,
        ∀ f : Lp ℂ 2 ν, A f =ᵐ[μ] fun x => ∫ y, K (x,y) * f y ∂ν := by
  have hU := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hV := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hProd : MemLp K 2 (μ.prod ν) := by
    apply (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).mpr
    refine (hU.mul_prod hV).mono' (hK.aestronglyMeasurable.norm.pow 2) ?_
    exact Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB p.1 p.2) _
  have hRow (x : X) : MemLp (fun y => star (K (x,y))) 2 ν := by
    have hVx : MemLp (fun y => ‖u x‖ * ‖v y‖) 2 ν := by
      change MemLp (‖u x‖ • fun y => ‖v y‖) 2 ν
      exact hv.norm.const_smul ‖u x‖
    have hKx : Measurable (fun y => K (x,y)) := hK.comp (measurable_const.prodMk measurable_id)
    exact hVx.mono' hKx.aestronglyMeasurable.star
      (Eventually.of_forall fun y => by simpa only [norm_star] using hB x y)
  exact ⟨hProd,hRow,productBoundContourKernelCLM hK hu hv hB,
    fun f => productBoundContourKernelCLM_ae hK hu hv hB f⟩

end WP.V5.Spectral.SchulzeExact
