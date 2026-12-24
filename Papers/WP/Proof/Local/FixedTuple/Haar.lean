import Papers.WP.Proof.Local.FixedTuple.Quotient
import Papers.WP.Proof.Local.CosetUnfolding.ActualFrames

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.Local.FixedTuple
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.CosetUnfolding

/-- Concrete Haar unfolding for the actual primitive-window tuple observable
on a fixed actual subgroup cover. Infinite coarea is allowed; every order,
including zero, retains its literal tuple sum. It is not yet the outer sum
over all paper carriers and makes no such geometric reindexing claim. -/
theorem actual_tuple_coset_unfolding (FH : FixedFrameHaarGeometry)
    (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma)) (R : ℝ) (j : ℕ)
    (S : Set (PrimitiveDeckTuple (subgroupSurface Gamma H) j))
    (hS : ConjugationInvariant (subgroupSurface Gamma H) j S)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in frameFundamentalSet Gamma,
      ∑' q : Deck Gamma ⧸ H, tupleSum (subgroupSurface Gamma H) R j S f
        ((q.out : PSL2)⁻¹*x) ∂modelFrameHaar)=
      ∫⁻ fr, quotientTupleSum (subgroupSurface Gamma H) R j S hS f fr
        ∂frameMeasure (subgroupSurface Gamma H) :=
  actual_quotient_frame_coset_unfolding FH Gamma H
    (quotientTupleSum (subgroupSurface Gamma H) R j S hS f)
    (measurable_quotientTupleSum (subgroupSurface Gamma H) R j S hS f hf)

end WP.V5.Local.FixedTuple
