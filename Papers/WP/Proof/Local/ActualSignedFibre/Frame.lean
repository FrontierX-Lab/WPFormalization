import Papers.WP.Proof.Local.ActualSupportFunctor.Functor
import Papers.WP.Proof.Local.CarrierIntegrability.Parts
import Papers.WP.Proof.Local.TupleIntegral.WindowTests

/-! Literal signed full-support frame integral on the SAME actual group.
Pointwise real sums use finite ordered factorial tuples. No finiteness or
integrability claim is assumed here; native consumers prove it separately. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.ActualSignedFibre
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.Local.Factorial WP.V5.Local.Factorial.InversionProof WP.V5.Local.WordLines
open WP.V5.Local.JointSupport WP.V5.Local.SupportFibreConjugacy
open WP.V5.Local.FixedTuple WP.V5.Local.SupportConjugation WP.V5.Local.CarrierIntegrability
open WP.V5.ActualSupportFunctor

/-- SAME actual frame quotient; positive and negative parts are literal finite
factorial integrals, rather than an arbitrary signed function or boundedness field. -/
def signedFrameValue (Gamma : CoreGroup) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ) (fr : FrameBundle Gamma.val) : ℝ :=
  (quotientRawTupleValue Gamma R j (fun a => ENNReal.ofReal (f a)) fr).toReal-
    (quotientRawTupleValue Gamma R j (fun a => ENNReal.ofReal (-f a)) fr).toReal

/-- Actual UNNORMALIZED signed frame integral. Its integrability on native
bounded cores is a proved consumer below, never an input field. -/
def signedFibre (Gamma : CoreGroup) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ) : ℝ :=
  ∫ fr, signedFrameValue Gamma R j f fr ∂frameMeasure Gamma.val

theorem measurable_signedFrameValue (Gamma : CoreGroup) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ) (hf : Measurable f) : Measurable (signedFrameValue Gamma R j f) :=
  ((measurable_quotientRawTupleValue Gamma R j _ hf.ennreal_ofReal).ennreal_toReal).sub
    ((measurable_quotientRawTupleValue Gamma R j _ hf.neg.ennreal_ofReal).ennreal_toReal)

theorem rawTupleValue_eq_finite_sum (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (x : PSL2) :
    rawTupleValue Gamma R j f x =
      ∑ t : OrderedTuple (framedConfiguration Gamma R x).atoms j,
        (rawTupleSet Gamma x j).indicator f (fun i => (t.val i).val) := by
  change (∫⁻ t, (rawTupleSet Gamma x j).indicator f t
    ∂orderedFactorialMeasure (framedConfiguration Gamma R x) j)=_
  rw [orderedFactorialMeasure,lintegral_finsetSum_measure]
  simp only [lintegral_dirac]

/-- Equality to the SOURCE finite tuple sum for every representative PSL frame. -/
theorem rawTupleValue_eq_source_tupleSum (S : WP.External.HyperbolicPacking.QuotientSurface)
    (h : DeckRegularity S) (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (x : PSL2) :
    rawTupleValue (sourceGroup S h) R j f x =
      tupleSum (sourceGroup S h) R j (relativeCoreSubset S (sourceGroup S h) j) f x := by
  rw [rawTupleValue_eq_finite_sum,tupleSum_eq_finite]
  apply Finset.sum_congr rfl
  intro t _ht
  let q := unreadTuple (sourceGroup S h) R j x t
  have hmem : ∀ i, backTuple x (fun k => (t.val k).val) i ∈ sourceDeck S := fun i => (q.val i).property
  have hs : (fun i => (t.val i).val) ∈ rawTupleSet (sourceGroup S h) x j ↔
      q ∈ relativeCoreSubset S (sourceGroup S h) j := by
    change ((∀ i, backTuple x (fun k => (t.val k).val) i ∈ sourceDeck S) ∧
      componentCoreFull (sourceGroup S h) (WP.V5.Local.TupleAnnular.shortBasedWords
        (backTuple x (fun k => (t.val k).val)))) ↔
      wordHullFillsDomain S (backTuple x (fun k => (t.val k).val))
    have he := source_wordHullFillsDomain_iff_componentCoreFull S h hCore _ hmem
    exact ⟨fun hp => he.mpr hp.2,fun hp => ⟨hmem,he.mp hp⟩⟩
  by_cases hq : q ∈ relativeCoreSubset S (sourceGroup S h) j
  · rw [Set.indicator_of_mem (hs.mpr hq),ite_eq_left hq]
  · rw [Set.indicator_of_notMem (fun hp => hq (hs.mp hp)),ite_eq_right hq]

theorem quotientRawTupleValue_eq_source (S : WP.External.HyperbolicPacking.QuotientSurface)
    (h : DeckRegularity S) (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
    (hi : (interior S.domain).Nonempty) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (fr : FrameBundle (sourceGroup S h)) :
    quotientRawTupleValue (sourceCoreGroup S h hCore hi) R j f fr=
      quotientTupleSum (sourceGroup S h) R j (relativeCoreSubset S (sourceGroup S h) j)
        (relativeCoreSubset_invariant S h hCore (sourceGroup S h) rfl j) f fr := by
  refine Quotient.inductionOn fr ?_
  intro x
  change rawTupleValue (sourceGroup S h) R j f x =
    tupleSum (sourceGroup S h) R j (relativeCoreSubset S (sourceGroup S h) j) f x
  exact rawTupleValue_eq_source_tupleSum S h hCore R j f x

theorem signedFrameValue_eq_source (S : WP.External.HyperbolicPacking.QuotientSurface)
    (h : DeckRegularity S) (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
    (hi : (interior S.domain).Nonempty) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ) (fr : FrameBundle (sourceGroup S h)) :
    signedFrameValue (sourceCoreGroup S h hCore hi) R j f fr=
      signedQuotientTupleSum (sourceGroup S h) R j (relativeCoreSubset S (sourceGroup S h) j)
        (relativeCoreSubset_invariant S h hCore (sourceGroup S h) rfl j) f fr := by
  unfold signedFrameValue signedQuotientTupleSum
  rw [quotientRawTupleValue_eq_source S h hCore hi,
    quotientRawTupleValue_eq_source S h hCore hi]

theorem signedFibre_eq_source_integral (S : WP.External.HyperbolicPacking.QuotientSurface)
    (h : DeckRegularity S) (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
    (hi : (interior S.domain).Nonempty) (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ) :
    signedFibre (sourceCoreGroup S h hCore hi) R j f=
      ∫ fr, signedQuotientTupleSum (sourceGroup S h) R j (relativeCoreSubset S (sourceGroup S h) j)
        (relativeCoreSubset_invariant S h hCore (sourceGroup S h) rfl j) f fr ∂frameMeasure (sourceGroup S h) := by
  unfold signedFibre
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (signedFrameValue_eq_source S h hCore hi R j f)

/-- Exact original K_R^j test restriction: the global zero extension is read
ONLY at the actual finite primitive-window tuple. No test-input injectivity
or alternative support measure is introduced. -/
theorem signedFrameValue_window_source_projection
    (S : WP.External.HyperbolicPacking.QuotientSurface)
    (h : DeckRegularity S) (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
    (hi : (interior S.domain).Nonempty) (R : ℝ) (j : ℕ)
    (f : WindowTuple R j → ℝ) (x : PSL2) :
    signedFrameValue (sourceCoreGroup S h hCore hi) R j (extendWindowTest f)
      (frameProjection (sourceGroup S h) x)=
      ∑ t : OrderedTuple (framedConfiguration (sourceGroup S h) R x).atoms j,
        if unreadTuple (sourceGroup S h) R j x t ∈ relativeCoreSubset S (sourceGroup S h) j
        then f (orderedTupleInWindow (sourceGroup S h) R (frameProjection (sourceGroup S h) x) j t)
        else 0 := by
  rw [signedFrameValue_eq_source,signedQuotientTupleSum_projection]
  apply Finset.sum_congr rfl
  intro t _ht
  split_ifs
  · exact extendWindowTest_apply f (orderedTupleInWindow (sourceGroup S h) R
      (frameProjection (sourceGroup S h) x) j t)
  · rfl
end WP.V5.ActualSignedFibre
