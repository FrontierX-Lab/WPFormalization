import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Differentiating a measured real fibre takes a pointwise limit of its
jointly measurable physical difference quotients. -/

noncomputable section
set_option autoImplicit false

open Filter Function Set MeasureTheory
open scoped Topology

namespace WP.V5.BoundaryRelabelProposal

variable {X : Type*} [MeasurableSpace X]

/-- A measurable family of real coordinates has a jointly measurable
fibre derivative on any measurable region where that derivative exists. -/
theorem measurable_zero_extended_fibre_derivative (f d : X → ℝ → ℝ)
    (C : Set (X × ℝ)) (hC : MeasurableSet C)
    (hf : Measurable fun p : X × ℝ => f p.1 p.2)
    (hD : ∀ p ∈ C, HasDerivAt (f p.1) (d p.1 p.2) p.2) :
    Measurable (C.indicator (fun p : X × ℝ => d p.1 p.2)) := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let q (n : ℕ) := C.indicator
    (fun p : X × ℝ => (δ n)⁻¹ * (f p.1 (p.2 + δ n) - f p.1 p.2))
  have hMeas (n) : Measurable (q n) := by
    have hShift : Measurable (fun p : X × ℝ => (p.1,p.2 + δ n)) :=
      measurable_fst.prodMk (measurable_snd.add measurable_const)
    exact (measurable_const.mul ((hf.comp hShift).sub hf)).indicator hC
  have hδ : Tendsto δ atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
    exact Eventually.of_forall (fun n => show δ n ≠ 0 from (show 0 < δ n by dsimp [δ]; positivity).ne')
  refine measurable_of_tendsto_metrizable hMeas (tendsto_pi_nhds.mpr fun p => ?_)
  by_cases hp : p ∈ C
  · simpa only [q,indicator_of_mem hp,Function.comp_def,smul_eq_mul] using
      ((hD p hp).tendsto_slope_zero.comp hδ)
  · simpa only [q,indicator_of_notMem hp] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

#print axioms measurable_zero_extended_fibre_derivative

end WP.V5.BoundaryRelabelProposal
