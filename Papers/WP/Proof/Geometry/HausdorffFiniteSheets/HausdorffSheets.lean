import Papers.WP.Proof.Geometry.HausdorffFiniteSheets.LocalSheets
import Mathlib.MeasureTheory.Measure.Hausdorff

noncomputable section
set_option autoImplicit false
universe u v
open Set MeasureTheory
namespace WP.V5.Stage1.FiniteSheetMeasure

/-- Exact H1 version for local metric sheets. The only multiplicity
assumption is the explicit normal at-most-two-fibre predicate. No actual
source graph, desired side count, perimeter or area is put into a field. -/
theorem hausdorff_one_le_twice_image_of_local_isometry
    {α : Type u} {β : Type v}
    [EMetricSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [MetricSpace β] [MeasurableSpace β] [BorelSpace β]
    (f : α → β) (hf : Continuous f)
    (hlocal : ∀ x : α, ∃ U : Set α, IsOpen U ∧ x ∈ U ∧
      Isometry (fun y : U => f y.val))
    {s : Set α} (hs : MeasurableSet s)
    (htwo : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
      f a = f b → f a = f c → a = b ∨ a = c ∨ b = c) :
    (Measure.hausdorffMeasure 1 : Measure α) s ≤
      2 * (Measure.hausdorffMeasure 1 : Measure β) (f '' s) := by
  apply measure_le_twice_image_of_local_preservation _ _ f hf ?_ hs htwo
  intro x
  obtain ⟨U,hU,hx,hi⟩ := hlocal x
  refine ⟨U,hU,hx,?_,?_⟩
  · intro a ha b hb he
    exact congrArg Subtype.val (hi.injective (show f (⟨a,ha⟩ : U) = f (⟨b,hb⟩ : U) from he))
  · intro A hAU _hA
    let T : Set U := Subtype.val ⁻¹' A
    have hsub : Subtype.val '' T = A := by
      ext a
      constructor
      · rintro ⟨b,hb,rfl⟩
        exact hb
      · intro ha
        exact ⟨⟨a,hAU ha⟩,ha,rfl⟩
    have him : (fun y : U => f y.val) '' T = f '' A := by
      rw [←hsub,image_image]
    calc
      (Measure.hausdorffMeasure 1 : Measure β) (f '' A) =
          (Measure.hausdorffMeasure 1 : Measure U) T := by
        rw [←him]
        exact hi.hausdorffMeasure_image (Or.inl (by norm_num)) T
      _ = (Measure.hausdorffMeasure 1 : Measure α) A := by
        have h := (isometry_subtype_coe : Isometry (Subtype.val : U → α)).hausdorffMeasure_image
          (Or.inl (by norm_num : (0 : ℝ) ≤ 1)) T
        rw [hsub] at h
        exact h.symm

end WP.V5.Stage1.FiniteSheetMeasure
