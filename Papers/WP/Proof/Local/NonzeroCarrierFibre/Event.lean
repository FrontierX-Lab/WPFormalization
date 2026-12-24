import Papers.WP.Proof.Local.ActualSignedFibre.Frame

/-! A nonzero actual signed frame fibre has an actual full-support tuple.
No integrability assumption, positivity of f, or default Bochner value is
used: the proof proves pointwise zero and then integral zero if the full
support event is empty. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.NonzeroCarrier
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation WP.V5.Local.WordLines
open WP.V5.Local.SupportFibreConjugacy WP.V5.Local.FixedTuple WP.V5.Local.JointSupport
open WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor
variable (S:QuotientSurface.{u}) (h:DeckRegularity S)
  (hCore:S.domain=CoreCover.coreDomain (sourceDeck S)) (hi:(interior S.domain).Nonempty)
local notation "Gamma"=>sourceCoreGroup S h hCore hi

include hCore in
theorem raw_event_empty_of_no_full (j:ℕ)
    (hNo:∀a:Fin j→PSL2,(∀i,a i∈sourceDeck S)→¬wordHullFillsDomain S a)
    (x:PSL2) : rawTupleSet (sourceGroup S h) x j=∅:=by
  ext t
  simp only [rawTupleSet,mem_ofPred_eq,mem_empty_iff_false,iff_false]
  rintro ⟨ht,hFull⟩
  exact hNo (backTuple x t) ht
    ((source_wordHullFillsDomain_iff_componentCoreFull S h hCore (backTuple x t) ht).mpr hFull)

theorem signed_frame_zero_of_no_full (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ)
    (hNo:∀a:Fin j→PSL2,(∀i,a i∈sourceDeck S)→¬wordHullFillsDomain S a) :
    ∀fr,signedFrameValue Gamma R j f fr=0:=by
  intro fr
  refine Quotient.inductionOn fr ?_
  intro x
  change (rawTupleValue (sourceGroup S h) R j (fun a=>ENNReal.ofReal (f a)) x).toReal-
    (rawTupleValue (sourceGroup S h) R j (fun a=>ENNReal.ofReal (-f a)) x).toReal=0
  have hp:∀g:(Fin j→PSL2)→ℝ≥0∞,rawTupleValue (sourceGroup S h) R j g x=0:=by
    intro g
    simp only [rawTupleValue,raw_event_empty_of_no_full S h hCore j hNo x,Set.indicator_empty,lintegral_zero]
  rw [hp,hp]
  simp only [ENNReal.toReal_zero,sub_self]

theorem signed_fibre_zero_of_no_full (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ)
    (hNo:∀a:Fin j→PSL2,(∀i,a i∈sourceDeck S)→¬wordHullFillsDomain S a) :
    signedFibre Gamma R j f=0:=by
  unfold signedFibre
  have hz: signedFrameValue Gamma R j f=fun _=>0:=
    funext (signed_frame_zero_of_no_full S h hCore hi R j f hNo)
  rw [hz,integral_zero]

theorem nonzero_signed_fibre_has_full_tuple (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ)
    (hn:signedFibre Gamma R j f≠0) :
    ∃a:Fin j→PSL2,(∀i,a i∈sourceDeck S)∧wordHullFillsDomain S a:=by
  by_contra he
  have hNo:∀a:Fin j→PSL2,(∀i,a i∈sourceDeck S)→¬wordHullFillsDomain S a:=by
    intro a ha hf
    exact he ⟨a,ha,hf⟩
  exact hn (signed_fibre_zero_of_no_full S h hCore hi R j f hNo)
end WP.V5.NonzeroCarrier
