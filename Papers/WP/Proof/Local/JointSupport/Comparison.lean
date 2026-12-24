import Papers.WP.Proof.Local.JointSupport.FiniteSum
import Papers.WP.Proof.Local.WordLines.SourceGraph
import Papers.WP.Proof.Local.SupportConjugation.Relative
import Papers.WP.Proof.Local.FixedTuple.FiniteSum

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types true
universe u
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Classical
namespace WP.V5.Local.JointSupport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.Local.Factorial WP.V5.Local.Factorial.InversionProof WP.V5.Local.FixedTuple
open WP.V5.Local.WordLines WP.V5.Local.WordMinimum WP.External.HyperbolicPacking

/-- Literal original source group with its derived core-interior witness. -/
def sourceCoreGroup (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
    (hi : (interior S.domain).Nonempty) : CoreGroup :=
  ⟨sourceGroup S h,by
    change (interior (CoreCover.coreDomain (sourceDeck S))).Nonempty
    rw [←hCore]
    exact hi⟩

/-- The new actual factorial integral is the EXISTING physical tupleSum,
with the ORIGINAL source wordHullFillsDomain support predicate. -/
theorem supportTupleValue_eq_source_tupleSum (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (hCore : S.domain=CoreCover.coreDomain (sourceDeck S)) (hi : (interior S.domain).Nonempty)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (p : ℍ × ℝ) :
    supportTupleValue R j (fun q => f q.2) (sourceCoreGroup S h hCore hi,p) =
      tupleSum (sourceGroup S h) R j (SupportConjugation.relativeCoreSubset S (sourceGroup S h) j) f (modelFrame p) := by
  rw [supportTupleValue_eq_finite_sum,tupleSum_eq_finite]
  apply Finset.sum_congr rfl
  intro t _ht
  let q := unreadTuple (sourceGroup S h) R j (modelFrame p) t
  have hmem : ∀ i, backTuple (modelFrame p) (fun k => (t.val k).val) i ∈ sourceDeck S :=
    fun i => (q.val i).property
  have hs : ((sourceCoreGroup S h hCore hi,p),fun i => (t.val i).val) ∈ supportTupleSet j ↔
      q ∈ SupportConjugation.relativeCoreSubset S (sourceGroup S h) j := by
    change ((∀ i, backTuple (modelFrame p) (fun k => (t.val k).val) i ∈ sourceDeck S) ∧
      componentCoreFull (sourceGroup S h)
        (TupleAnnular.shortBasedWords (backTuple (modelFrame p) (fun k => (t.val k).val)))) ↔
      SupportConjugation.wordHullFillsDomain S (backTuple (modelFrame p) (fun k => (t.val k).val))
    have he := source_wordHullFillsDomain_iff_componentCoreFull S h hCore _ hmem
    exact ⟨fun hp => he.mpr hp.2,fun hp => ⟨hmem,he.mp hp⟩⟩
  by_cases hq : q ∈ SupportConjugation.relativeCoreSubset S (sourceGroup S h) j
  · rw [Set.indicator_of_mem (hs.mpr hq),ite_eq_left hq]
  · rw [Set.indicator_of_notMem (fun hp => hq (hs.mp hp)),ite_eq_right hq]

/-- Exact original intrinsic oriented frame-quotient fibre, with its SAME
non-normalized frameMeasure. No finite-area complete cover, inverse-area
factor, arbitrary observable or desired fibre equality is assumed. -/
theorem supportCoordinateFibre_eq_source_quotient_fibre (S : QuotientSurface.{u})
    (h : DeckRegularity S) (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
    (hi : (interior S.domain).Nonempty) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    supportCoordinateFibre R j (fun q => f q.2) (sourceCoreGroup S h hCore hi) =
      ∫⁻ fr, quotientTupleSum (sourceGroup S h) R j
        (SupportConjugation.relativeCoreSubset S (sourceGroup S h) j)
        (SupportConjugation.relativeCoreSubset_invariant S h hCore (sourceGroup S h) rfl j) f fr
          ∂frameMeasure (sourceGroup S h) := by
  rw [supportCoordinateFibre_eq_frameCoordinates]
  simp_rw [supportTupleValue_eq_source_tupleSum S h hCore hi R j f]
  rw [frameMeasure,lintegral_map]
  · apply lintegral_congr
    intro p
    exact (quotientTupleSum_projection (sourceGroup S h) R j _ _ f (modelFrame p)).symm
  · exact measurable_quotientTupleSum (sourceGroup S h) R j _ _ f hf
  · exact (continuous_frameProjection (sourceGroup S h)).measurable.comp continuous_modelFrame.measurable

end WP.V5.Local.JointSupport
