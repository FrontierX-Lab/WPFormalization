import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace WP.Geometry
open scoped ContDiff Manifold

variable {E E' M M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace M'] [ChartedSpace E' M']

/-- Restricting the field in the smoothness condition leaves both actual charted spaces
and topologies unchanged. -/
theorem contMDiffAt_complex_to_real {n : ℕ∞ω} {f : M → M'} {x : M}
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E') n f x) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E') n f x := by
  rw [contMDiffAt_iff] at hf ⊢
  refine ⟨hf.1, ?_⟩
  exact hf.2.restrict_scalars ℝ

theorem contMDiff_complex_to_real {n : ℕ∞ω} {f : M → M'}
    (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E') n f) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E') n f :=
  fun x => contMDiffAt_complex_to_real (hf x)

section Product
variable {F F' N N' : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F']
  [TopologicalSpace N] [ChartedSpace (ModelProd E F) N]
  [TopologicalSpace N'] [ChartedSpace (ModelProd E' F') N']

theorem contMDiff_complex_prod_to_real {n : ℕ∞ω} {f : N → N'}
    (hf : ContMDiff (𝓘(ℂ,E).prod 𝓘(ℂ,F)) (𝓘(ℂ,E').prod 𝓘(ℂ,F')) n f) :
    ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,F)) (𝓘(ℝ,E').prod 𝓘(ℝ,F')) n f := by
  intro x
  have hx := hf x
  rw [contMDiffAt_iff] at hx ⊢
  exact ⟨hx.1,hx.2.restrict_scalars ℝ⟩

end Product
end WP.Geometry
