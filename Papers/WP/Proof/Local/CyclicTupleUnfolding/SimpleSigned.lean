import Papers.WP.Proof.Local.CyclicTupleUnfolding.SimpleAdapter
import Papers.WP.Proof.Local.CyclicTupleUnfolding.SignedIntegral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Stage1.CyclicUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.RootClosed
open WP.V5.Local.FixedTuple WP.V5.Local.CosetUnfolding WP.V5.Local.CarrierIntegrability
open WP.V5.Stage1.PositiveTupleSplit
open WP.External.HyperbolicPacking

/-- The signed simple-waist expansion over ORIGINAL unoriented geodesics.
The absolute cover-fibre sum is derived finite from the true NONNEGATIVE
partition and the finite-area ORIGINAL source, never from finite cover area. -/
theorem simple_signed_cyclic_cover_expansion (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    [IsFiniteMeasure (frameMeasure (sourceGroup B.surface h))]
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : (Fin j → PSL2) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a, |f a|≤C) :
    Summable (fun gamma : SimpleCurve B => ∫ fr, signedQuotientTupleSum
      (subgroupSurface (sourceGroup B.surface h)
        (Subgroup.zpowers (sourceCurveAxis B.surface B.curves h gamma.val).deck)) R j univ
      (univ_tuple_invariant _ j) f fr ∂frameMeasure
        (subgroupSurface (sourceGroup B.surface h)
          (Subgroup.zpowers (sourceCurveAxis B.surface B.curves h gamma.val).deck))) ∧
    (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j (simpleCyclicTupleSubset B hc h j)
      (simpleCyclicTupleSubset_invariant B hc h j) f fr ∂frameMeasure (sourceGroup B.surface h))=
      ∑' gamma : SimpleCurve B, ∫ fr, signedQuotientTupleSum
        (subgroupSurface (sourceGroup B.surface h)
          (Subgroup.zpowers (sourceCurveAxis B.surface B.curves h gamma.val).deck)) R j univ
        (univ_tuple_invariant _ j) f fr ∂frameMeasure
          (subgroupSurface (sourceGroup B.surface h)
            (Subgroup.zpowers (sourceCurveAxis B.surface B.curves h gamma.val).deck)) := by
  let G (gamma : SimpleCurve B) := subgroupSurface (sourceGroup B.surface h)
    (Subgroup.zpowers (sourceCurveAxis B.surface B.curves h gamma.val).deck)
  let A (gamma : SimpleCurve B) := ∫⁻ fr, quotientTupleSum (G gamma) R j univ
    (univ_tuple_invariant _ j) (fun a => ENNReal.ofReal |f a|) fr ∂frameMeasure (G gamma)
  let P (gamma : SimpleCurve B) := ∫⁻ fr, quotientTupleSum (G gamma) R j univ
    (univ_tuple_invariant _ j) (fun a => ENNReal.ofReal (f a)) fr ∂frameMeasure (G gamma)
  let N (gamma : SimpleCurve B) := ∫⁻ fr, quotientTupleSum (G gamma) R j univ
    (univ_tuple_invariant _ j) (fun a => ENNReal.ofReal (-f a)) fr ∂frameMeasure (G gamma)
  have hAbs := finite_source_absolute_subset_integral (sourceGroup B.surface h) R hR j
    (simpleCyclicTupleSubset B hc h j) (simpleCyclicTupleSubset_invariant B hc h j) f C hC
  have hA : (∑' gamma, A gamma)≠⊤ := by
    rw [←simple_cyclic_cover_expansion B hc h R j hj _ hf.abs.ennreal_ofReal]
    exact hAbs
  have hPA (gamma) : P gamma≤A gamma := lintegral_mono
    (quotientTupleSum_mono (G gamma) R j univ (univ_tuple_invariant _ j) _ _
      (fun a => ENNReal.ofReal_le_ofReal (le_abs_self (f a))))
  have hNA (gamma) : N gamma≤A gamma := lintegral_mono
    (quotientTupleSum_mono (G gamma) R j univ (univ_tuple_invariant _ j) _ _
      (fun a => ENNReal.ofReal_le_ofReal (neg_le_abs (f a))))
  have hP : (∑' gamma, P gamma)≠⊤ := ne_top_of_le_ne_top hA (ENNReal.tsum_le_tsum hPA)
  have hN : (∑' gamma, N gamma)≠⊤ := ne_top_of_le_ne_top hA (ENNReal.tsum_le_tsum hNA)
  have hSp := ENNReal.summable_toReal hP
  have hSn := ENNReal.summable_toReal hN
  have hLocal (gamma : SimpleCurve B) :
      (∫ fr, signedQuotientTupleSum (G gamma) R j univ (univ_tuple_invariant _ j) f fr
        ∂frameMeasure (G gamma))=(P gamma).toReal-(N gamma).toReal :=
    (signed_integral_parts (G gamma) R j univ (univ_tuple_invariant _ j) f hf _
      (ENNReal.ne_top_of_tsum_ne_top hA gamma)).2
  have hEq : (fun gamma : SimpleCurve B => ∫ fr, signedQuotientTupleSum (G gamma) R j univ
      (univ_tuple_invariant _ j) f fr ∂frameMeasure (G gamma))=
        (fun gamma => (P gamma).toReal-(N gamma).toReal) := funext hLocal
  refine ⟨?_,?_⟩
  · change Summable (fun gamma => ∫ fr, signedQuotientTupleSum (G gamma) R j univ
      (univ_tuple_invariant _ j) f fr ∂frameMeasure (G gamma))
    rw [hEq]
    exact hSp.sub hSn
  · change (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j (simpleCyclicTupleSubset B hc h j)
      (simpleCyclicTupleSubset_invariant B hc h j) f fr ∂frameMeasure (sourceGroup B.surface h))=
        ∑' gamma, ∫ fr, signedQuotientTupleSum (G gamma) R j univ (univ_tuple_invariant _ j) f fr
          ∂frameMeasure (G gamma)
    rw [hEq,(signed_integral_parts (sourceGroup B.surface h) R j (simpleCyclicTupleSubset B hc h j)
      (simpleCyclicTupleSubset_invariant B hc h j) f hf _ hAbs).2]
    rw [simple_cyclic_cover_expansion B hc h R j hj (fun a => ENNReal.ofReal (f a)) hf.ennreal_ofReal,
      simple_cyclic_cover_expansion B hc h R j hj (fun a => ENNReal.ofReal (-f a)) hf.neg.ennreal_ofReal]
    change (∑' gamma, P gamma).toReal-(∑' gamma, N gamma).toReal=
      ∑' gamma, ((P gamma).toReal-(N gamma).toReal)
    rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hP),
      ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hN)]
    exact (hSp.tsum_sub hSn).symm

end WP.V5.Stage1.CyclicUnfold
