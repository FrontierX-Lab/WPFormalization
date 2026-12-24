import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiParameter
import Mathlib.MeasureTheory.Function.Jacobian

/-! Reflection in the circle preserves the null ideal of planar Lebesgue measure. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology ContDiff ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

theorem reflect_null {s : Set ℂ} (hs : volume s = 0) :
    volume ((fun z : ℂ => (conj z)⁻¹) ⁻¹' s) = 0 := by
  let f : ℂ → ℂ := fun z => (conj z)⁻¹
  have hi (z : ℂ) : f (f z) = z := by simp [f]
  have hd : DifferentiableOn ℝ f (s \ {0}) := by
    intro z hz
    have hn : conj z ≠ 0 := by simpa using (show z ≠ 0 from hz.2)
    exact (Complex.conjCLE.differentiableAt.inv hn).differentiableWithinAt
  have hm := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd
    (measure_mono_null sdiff_subset hs)
  refine measure_mono_null (t := insert (0 : ℂ) (f '' (s \ {0}))) ?_ ?_
  · intro z hz
    by_cases h : z = 0
    · exact Or.inl h
    · have h' : f z ≠ 0 := by simpa [f] using h
      exact Or.inr ⟨f z, ⟨hz, h'⟩, hi z⟩
  · rw [Set.insert_eq]
    exact measure_union_null (measure_singleton 0) hm

theorem reflecting {p : ℂ → Prop} (h : ∀ᵐ z, p z) : ∀ᵐ z, p ((conj z)⁻¹) := by
  rw [ae_iff] at h ⊢
  exact reflect_null h

end WP.Analysis.PlanarRegularity.Beltrami
