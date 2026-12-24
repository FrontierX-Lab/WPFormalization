import Mathlib.MeasureTheory.Integral.Pi

/-! The complex test of a parent and the finite vector of its children.
The parent law keeps all outgoing displacements together. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

theorem spatial_product_integral {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {k : ℕ} (μ : Measure α) (ν : Measure β) [SFinite ν]
    (Q : Fin k → Measure γ) [∀ i, IsFiniteMeasure (Q i)] (w : ℝ≥0∞)
    (F : α → β × (Fin k → γ)) (hF : Measurable F)
    (hLaw : μ.map F = w • (ν.prod (Measure.pi Q)))
    (f : β → ℂ) (hf : Measurable f) (g : Fin k → γ → ℂ) (hg : ∀ i, Measurable (g i)) :
    (∫ x, f (F x).1 * ∏ i, g i ((F x).2 i) ∂μ) =
      w.toReal • ((∫ y, f y ∂ν) * ∏ i, ∫ z, g i z ∂Q i) := by
  let b (x : Fin k → γ) := ∏ i, g i (x i)
  have hb : Measurable b :=
    Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)
  let p (x : β × (Fin k → γ)) := f x.1 * b x.2
  have hp : Measurable p := (hf.comp measurable_fst).mul (hb.comp measurable_snd)
  change (∫ x, p (F x) ∂μ) = _
  rw [← integral_map hF.aemeasurable hp.aestronglyMeasurable,hLaw,integral_smul_measure]
  congr 1
  exact (integral_prod_mul (μ := ν) (ν := Measure.pi Q) f b).trans
    (congrArg ((∫ y, f y ∂ν) * ·) (integral_fintype_prod_eq_prod (μ := Q) g))

end WP.V5.Brownian.BC.OrdinaryOffspring
