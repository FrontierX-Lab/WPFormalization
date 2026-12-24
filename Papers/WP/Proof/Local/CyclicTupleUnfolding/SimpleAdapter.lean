import Papers.WP.Proof.Local.CyclicTupleUnfolding.Integral
import Papers.WP.Proof.Local.PositiveTupleSplit.SimpleIndex

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Stage1.CyclicUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.RootClosed WP.V5.Local.TupleAnnular WP.V5.Local.FixedTuple WP.V5.Local.TupleIntegral
open WP.V5.Local.CosetUnfolding WP.V5.Local.CyclicCosets WP.V5.Local.SupportConjugation
open WP.V5.Stage1.PositiveTupleSplit
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry WP.External.ShortFillingGeometry

lemma quotientTupleSum_eq_of_subset_eq (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (S T : Set (PrimitiveDeckTuple Gamma j)) (hS : ConjugationInvariant Gamma j S)
    (hT : ConjugationInvariant Gamma j T) (he : S=T) (f : (Fin j → PSL2) → ℝ≥0∞) :
    quotientTupleSum Gamma R j S hS f=quotientTupleSum Gamma R j T hT f := by
  cases he
  rfl

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)

/-- The original unoriented simple-class event is EXACTLY the conjugacy
orbit of the whole primitive cyclic source subgroup, not individual free
conjugacy classes with unrelated conjugators. -/
theorem simpleClassTupleSubset_eq_cyclicOrbit (gamma : SimpleCurve B) (j : ℕ) :
    simpleClassTupleSubset B hc h gamma j =
      cyclicOrbitTupleSubset (sourceGroup B.surface h)
        (sourceCurveAxis B.surface B.curves h gamma.val).deck j := by
  ext a
  let r0 := sourceCurveAxis B.surface B.curves h gamma.val
  constructor
  · rintro ⟨r,hG,hClass⟩
    have h0 : B.curves.classOf (axisToSource B.surface hc h r0)=gamma.val :=
      sourceCurveAxis_class B.surface hc h B.curves gamma.val
    have he := (B.curves.class_eq_iff (axisToSource B.surface hc h r0)
      (axisToSource B.surface hc h r)).mp (h0.trans hClass.symm)
    obtain ⟨g,hg⟩ := (conjugacy_transport B.surface h r0.deck r.deck).mpr he
    refine ⟨g,?_⟩
    rw [hG,cyclic_conjugate_group]
    rcases hg with hg | hg
    · rw [hg]
    · have hi : g*r0.deck⁻¹*g⁻¹=(g*r0.deck*g⁻¹)⁻¹ := by group
      rw [hg,hi]
      change Subgroup.zpowers (((g*r0.deck*g⁻¹ : Deck (sourceGroup B.surface h)) : PSL2)⁻¹)=_
      rw [Subgroup.zpowers_inv]
  · rintro ⟨g,hG⟩
    refine ⟨conjugateAxis _ g r0,?_,?_⟩
    · rw [cyclic_conjugate_group] at hG
      exact hG
    · rw [source_class_conjugate_axis B.surface hc B.curves h g r0]
      exact sourceCurveAxis_class B.surface hc h B.curves gamma.val

/-- Exact unnormalized cyclic-cover fibre for ONE original simple geodesic.
The positive generator's physical period is B.curves.length gamma. -/
theorem simple_class_cyclic_frame_integral (gamma : SimpleCurve B) (R : ℝ) (j : ℕ) (hj : 0<j)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j
      (simpleClassTupleSubset B hc h gamma j) (simpleClassTupleSubset_invariant B hc h gamma j) f fr
        ∂frameMeasure (sourceGroup B.surface h))=
      ∫⁻ fr, quotientTupleSum
        (subgroupSurface (sourceGroup B.surface h)
          (Subgroup.zpowers (sourceCurveAxis B.surface B.curves h gamma.val).deck)) R j univ
        (univ_tuple_invariant _ j) f fr ∂frameMeasure
          (subgroupSurface (sourceGroup B.surface h)
            (Subgroup.zpowers (sourceCurveAxis B.surface B.curves h gamma.val).deck)) := by
  rw [quotientTupleSum_eq_of_subset_eq (sourceGroup B.surface h) R j
    (simpleClassTupleSubset B hc h gamma j)
    (cyclicOrbitTupleSubset (sourceGroup B.surface h) (sourceCurveAxis B.surface B.curves h gamma.val).deck j)
    (simpleClassTupleSubset_invariant B hc h gamma j)
    (cyclicOrbitTupleSubset_invariant _ _ j hj)
    (simpleClassTupleSubset_eq_cyclicOrbit B hc h gamma j) f]
  exact cyclic_orbit_frame_integral (sourceGroup B.surface h)
    (sourceCurveAxis B.surface B.curves h gamma.val).deck
    (axis_native_primitive _ _) R j hj f hf

/-- The complete NONNEGATIVE simple-waist term indexed by the ORIGINAL
unoriented simple curves, now in their actual complete cyclic covers.
No choice of universal model or finite cover area is assumed. -/
theorem simple_cyclic_cover_expansion (R : ℝ) (j : ℕ) (hj : 0<j)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j (simpleCyclicTupleSubset B hc h j)
      (simpleCyclicTupleSubset_invariant B hc h j) f fr ∂frameMeasure (sourceGroup B.surface h))=
      ∑' gamma : SimpleCurve B, ∫⁻ fr, quotientTupleSum
        (subgroupSurface (sourceGroup B.surface h)
          (Subgroup.zpowers (sourceCurveAxis B.surface B.curves h gamma.val).deck)) R j univ
        (univ_tuple_invariant _ j) f fr ∂frameMeasure
          (subgroupSurface (sourceGroup B.surface h)
            (Subgroup.zpowers (sourceCurveAxis B.surface B.curves h gamma.val).deck)) := by
  rw [simple_class_frame_integral_partition B hc h R j f hf]
  apply tsum_congr
  intro gamma
  exact simple_class_cyclic_frame_integral B hc h gamma R j hj f hf

end WP.V5.Stage1.CyclicUnfold
