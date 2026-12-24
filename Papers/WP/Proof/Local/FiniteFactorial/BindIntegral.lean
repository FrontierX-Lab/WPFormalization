import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Bochner integration for the existing Giry bind, deduced from Mathlib's
kernel composition theorem. No s-finiteness or extra moment bound is assumed. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
universe u v
namespace WP.V5.Local.Factorial.InversionProof
variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]

theorem integrable_integral_bind (mu : Measure α) (k : α → Measure β)
    (hk : Measurable k) (f : β → ℝ) (hf : Integrable f (mu.bind k)) :
    Integrable (fun x => ∫ y, f y ∂k x) mu := by
  let K : Kernel α β := ⟨k, hk⟩
  have he : (K ∘ₖ Kernel.const Unit mu) () = mu.bind k := rfl
  have hg : Integrable f ((K ∘ₖ Kernel.const Unit mu) ()) := he.symm ▸ hf
  exact hg.integral_comp

theorem integral_bind (mu : Measure α) (k : α → Measure β) (hk : Measurable k)
    (f : β → ℝ) (hf : Integrable f (mu.bind k)) :
    (∫ y, f y ∂mu.bind k) = ∫ x, ∫ y, f y ∂k x ∂mu := by
  let K : Kernel α β := ⟨k, hk⟩
  have he : (K ∘ₖ Kernel.const Unit mu) () = mu.bind k := rfl
  exact ProbabilityTheory.Kernel.integral_comp (κ := Kernel.const Unit mu)
    (η := K) (a := ()) (he.symm ▸ hf)

end WP.V5.Local.Factorial.InversionProof
