import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space

/-! The separated original radial kernel can be differentiated against
any actual L² test using the square-integrable normal envelope. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

/-- The actual Bochner kernel integral has the original measured normal
kernel as its derivative on the compact transition band. -/
theorem physical_radial_kernel_integral_hasDerivAt {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (V : Set ℝ) (hV : IsOpen V) (x₀ : ℝ) (hx : x₀ ∈ V)
    (K D : ℝ → X → ℂ) (u : X → ℂ) (hu : MemLp u 2 μ)
    (hK : ∀ x ∈ V, MemLp (K x) 2 μ) (hD : MemLp (D x₀) 2 μ)
    (b : X → ℝ) (hb : MemLp b 2 μ)
    (hDom : ∀ᵐ q ∂μ, ∀ x ∈ V, ‖D x q‖ ≤ ‖b q‖)
    (hDeriv : ∀ᵐ q ∂μ, ∀ x ∈ V, HasDerivAt (fun y => K y q) (D x q) x) :
    HasDerivAt (fun x => ∫ q, K x q * u q ∂μ) (∫ q, D x₀ q * u q ∂μ) x₀ := by
  let F (x : ℝ) (q : X) := K x q * u q
  let G (x : ℝ) (q : X) := D x q * u q
  let M (q : X) := ‖b q‖ * ‖u q‖
  have hF : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ := by
    filter_upwards [hV.mem_nhds hx] with x hx'
    exact (hK x hx').aestronglyMeasurable.mul hu.aestronglyMeasurable
  have hG : AEStronglyMeasurable (G x₀) μ := hD.aestronglyMeasurable.mul hu.aestronglyMeasurable
  have hI : Integrable M μ := hb.norm.integrable_mul hu.norm
  have hDif : ∀ᵐ q ∂μ, ∀ x ∈ V, HasDerivAt (fun y => F y q) (G x q) x :=
    hDeriv.mono fun q hq x h => (hq x h).mul_const _
  have hM : ∀ᵐ q ∂μ, ∀ x ∈ V, ‖G x q‖ ≤ M q := hDom.mono fun q hq x h => by
    rw [show ‖G x q‖ = ‖D x q‖ * ‖u q‖ from norm_mul _ _]
    exact mul_le_mul_of_nonneg_right (hq x h) (norm_nonneg _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := M) (hV.mem_nhds hx) hF
    ((hK x₀ hx).integrable_mul hu) hG hM hI hDif).2

end WP.V5.Spectral.SchulzeExact
