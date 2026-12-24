import Papers.WP.Proof.Local.NonzeroCarrierFibre.Event

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Stage1.NonzeroCommonCut
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation WP.V5.Local.WordLines
open WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.SupportFibreConjugacy WP.V5.Local.FixedTuple WP.V5.Local.JointSupport
open WP.V5.ActualSupportFunctor
variable (S : QuotientSurface.{u}) (h : DeckRegularity S)
  (hCore : S.domain=CoreCover.coreDomain (sourceDeck S)) (hi : (interior S.domain).Nonempty)

/-- Empty genuine full-support event forces the literal original NN fibre
zero, without assumptions on test measurability or finite complete-cover
mass. This uses the actual area-angle coordinates and empty raw indicator. -/
theorem nn_fibre_zero_of_no_full (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞)
    (hNo : ∀a : Fin j→PSL2,(∀i,a i∈sourceDeck S)→¬wordHullFillsDomain S a) :
    actualFibre R j f (sourceCoreGroup S h hCore hi)=0:=by
  unfold actualFibre
  rw [supportCoordinateFibre_eq_frameCoordinates]
  have hz (p : ℍ×ℝ) : supportTupleValue R j (fun q=>f q.2) (sourceCoreGroup S h hCore hi,p)=0:=by
    have hr : rawTupleValue (sourceGroup S h) R j f (modelFrame p)=0:=by
      simp only [rawTupleValue,WP.V5.NonzeroCarrier.raw_event_empty_of_no_full S h hCore j hNo
        (modelFrame p),Set.indicator_empty,lintegral_zero]
    exact (rawTupleValue_modelFrame (sourceCoreGroup S h hCore hi) R j f p).symm.trans hr
  simp_rw [hz,lintegral_zero]

/-- Nonzero ORIGINAL NN support fibre internally supplies an actual tuple
in the SAME source deck group that fills the SAME true partial core. No
all-edge-star, positivity, test regularity or source-result field is added. -/
theorem nonzero_nn_fibre_has_full_tuple (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞)
    (hn : actualFibre R j f (sourceCoreGroup S h hCore hi)≠0) :
    ∃a : Fin j→PSL2,(∀i,a i∈sourceDeck S)∧wordHullFillsDomain S a:=by
  by_contra he
  have hNo : ∀a : Fin j→PSL2,(∀i,a i∈sourceDeck S)→¬wordHullFillsDomain S a:=by
    intro a ha hfull
    exact he ⟨a,ha,hfull⟩
  exact hn (nn_fibre_zero_of_no_full S h hCore hi R j f hNo)

end WP.V5.Stage1.NonzeroCommonCut
