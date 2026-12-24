import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteTreeReflection
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteMarkAreaKernel

/-! The same geometrically realized strict finite law is invariant under
reflection of the actual ordered angle tree. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common

/-- Reflecting the actual strict finite BC sample gives exactly the same
strict sample law, including the angular data of each branch. -/
theorem reflectStrictFiniteTree_preserves_original_law (N : ℕ) (hN : 0 < N) :
    MeasurePreserving (reflectStrictFiniteTree 0) (strictFiniteBCTreeLaw N) (strictFiniteBCTreeLaw N) := by
  refine ⟨measurable_reflectStrictFiniteTree 0,?_⟩
  let μ := strictFiniteBCTreeLaw N
  let includeStrict : StrictFiniteTree 0 → FiniteTree := Subtype.val
  have hEmb : MeasurableEmbedding includeStrict :=
    MeasurableEmbedding.subtype_coe (SourceConstruction.measurableSet_finiteStrict 0)
  apply hEmb.map_injective
  calc
    (μ.map (reflectStrictFiniteTree 0)).map includeStrict =
        μ.map (includeStrict ∘ reflectStrictFiniteTree 0) :=
      Measure.map_map hEmb.measurable (measurable_reflectStrictFiniteTree 0)
    _ = μ.map (reflectFiniteTree ∘ includeStrict) := rfl
    _ = (μ.map includeStrict).map reflectFiniteTree :=
      (Measure.map_map measurable_reflectFiniteTree hEmb.measurable).symm
    _ = μ.map includeStrict := by
      change ((strictFiniteBCTreeLaw N).map Subtype.val).map reflectFiniteTree =
        (strictFiniteBCTreeLaw N).map Subtype.val
      rw [strictFiniteBCTreeLaw_map_val N hN, (reflectFiniteTree_fixedSize_preserving 0 N).map_eq]

end WP.V5.Brownian.BC.WPQStarClassCoupling
