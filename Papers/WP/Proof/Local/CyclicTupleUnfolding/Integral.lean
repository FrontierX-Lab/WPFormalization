import Papers.WP.Proof.Local.CyclicTupleUnfolding.Sum
import Papers.WP.Proof.Local.FixedTuple.Haar
import Papers.WP.Proof.Local.FrameHaar.Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Stage1.CyclicUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.RootClosed
open WP.V5.Local.CosetUnfolding WP.V5.Local.FixedTuple WP.V5.Local.TupleIntegral

lemma univ_tuple_invariant (Gamma : SurfaceGroup) (j : ℕ) :
    ConjugationInvariant Gamma j univ := by intro g a;simp

/-- Actual elementary cyclic orbital formula, for arbitrary positive arity
and Borel tuple tests. No cofinite assumption is made on the cyclic cover;
its frame measure is the fixed unnormalized area-times-angle measure. -/
theorem cyclic_orbit_frame_integral (Gamma : SurfaceGroup) (c : Deck Gamma)
    (hc : NativePrimitive Gamma c) (R : ℝ) (j : ℕ) (hj : 0<j)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ fr, quotientTupleSum Gamma R j (cyclicOrbitTupleSubset Gamma c j)
      (cyclicOrbitTupleSubset_invariant Gamma c j hj) f fr ∂frameMeasure Gamma)=
      ∫⁻ fr, quotientTupleSum (subgroupSurface Gamma (Subgroup.zpowers c)) R j univ
        (univ_tuple_invariant _ j) f fr ∂frameMeasure (subgroupSurface Gamma (Subgroup.zpowers c)) := by
  rw [frameMeasure_eq_restricted_modelHaar,lintegral_map
    (measurable_quotientTupleSum Gamma R j (cyclicOrbitTupleSubset Gamma c j)
      (cyclicOrbitTupleSubset_invariant Gamma c j hj) f hf)
    (continuous_frameProjection Gamma).measurable]
  change (∫⁻ x in frameFundamentalSet Gamma,
    tupleSum Gamma R j (cyclicOrbitTupleSubset Gamma c j) f x ∂modelFrameHaar)=_
  calc
    _ = ∫⁻ x in frameFundamentalSet Gamma, ∑' q : Deck Gamma ⧸ Subgroup.zpowers c,
        tupleSum (subgroupSurface Gamma (Subgroup.zpowers c)) R j univ f ((q.out : PSL2)⁻¹*x)
          ∂modelFrameHaar := lintegral_congr (fun x => cyclic_orbit_tuple_coset_sum Gamma c hc R j hj x f)
    _ = _ := actual_tuple_coset_unfolding FrameHaar.fixedFrameHaarGeometry Gamma
      (Subgroup.zpowers c) R j univ (univ_tuple_invariant _ j) f hf

end WP.V5.Stage1.CyclicUnfold
