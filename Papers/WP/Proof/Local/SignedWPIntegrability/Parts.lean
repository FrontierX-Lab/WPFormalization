import Papers.WP.Proof.Local.SignedWPIntegrability.Nonnegative

/-! The actual same-frame positive/negative decomposition. Absolute
finiteness is an analytic intermediate input here and is PRODUCED for the
original represented/window family in Family.lean. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.SignedWP
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.WordLines WP.V5.Local.JointSupport WP.V5.Local.SupportFibreConjugacy
open WP.V5.Local.FGIntrinsicFiber WP.V5.Local.FixedTuple WP.V5.Local.SupportConjugation
open WP.V5.ActualSupportFunctor WP.V5.ActualSignedFibre WP.V5.CalibratedFamily WP.V5.Stage1

local instance (Gamma : SurfaceGroup) : IsCancelSMul Gamma.val.group ℍ :=
  UniformPrimitiveProof.free_psl_of_discrete_torsionFree Gamma.val.group Gamma.property.2

lemma actualFibre_eq_frame (Gamma : CoreGroup) (R : ℝ) (j : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f) :
    actualFibre R j f Gamma=∫⁻ fr, quotientRawTupleValue Gamma R j f fr ∂frameMeasure Gamma.val :=
  supportCoordinateFibre_eq_quotientRawTupleValue Gamma R j f hf

lemma quotientRawTupleValue_mono (Gamma : CoreGroup) (R : ℝ) (j : ℕ)
    (f g : (Fin j→PSL2)→ℝ≥0∞) (hfg : ∀ a, f a≤g a) (fr : FrameBundle Gamma.val) :
    quotientRawTupleValue Gamma R j f fr≤quotientRawTupleValue Gamma R j g fr := by
  refine Quotient.inductionOn fr ?_
  intro x
  change rawTupleValue Gamma.val R j f x≤rawTupleValue Gamma.val R j g x
  unfold rawTupleValue
  apply lintegral_mono
  intro a
  by_cases ha : a∈rawTupleSet Gamma.val x j
  · simp only [Set.indicator_of_mem ha]
    exact hfg a
  · simp only [Set.indicator_of_notMem ha,le_refl]

/-- Exact ACTUAL raw frame-function integrability and NN parts. The finite
absolute integral is a generic intermediate analytic premise, never a new
source field or a premise of the represented-family producer. -/
theorem actual_signed_parts (Gamma : CoreGroup) (R : ℝ) (j : ℕ)
    (f : (Fin j→PSL2)→ℝ) (hf : Measurable f)
    (hAbs : actualFibre R j (fun a=>ENNReal.ofReal |f a|) Gamma≠⊤) :
    actualFibre R j (fun a=>ENNReal.ofReal (f a)) Gamma≠⊤ ∧
    actualFibre R j (fun a=>ENNReal.ofReal (-f a)) Gamma≠⊤ ∧
    Integrable (signedFrameValue Gamma R j f) (frameMeasure Gamma.val) ∧
    signedFibre Gamma R j f=
      (actualFibre R j (fun a=>ENNReal.ofReal (f a)) Gamma).toReal-
      (actualFibre R j (fun a=>ENNReal.ofReal (-f a)) Gamma).toReal := by
  have hp:=measurable_quotientRawTupleValue Gamma R j (fun a=>ENNReal.ofReal (f a)) hf.ennreal_ofReal
  have hn:=measurable_quotientRawTupleValue Gamma R j (fun a=>ENNReal.ofReal (-f a)) hf.neg.ennreal_ofReal
  have habs : (∫⁻ fr, quotientRawTupleValue Gamma R j (fun a=>ENNReal.ofReal |f a|) fr
      ∂frameMeasure Gamma.val)≠⊤ := by
    rw [←actualFibre_eq_frame Gamma R j _ hf.abs.ennreal_ofReal]
    exact hAbs
  have hpi : (∫⁻ fr, quotientRawTupleValue Gamma R j (fun a=>ENNReal.ofReal (f a)) fr
      ∂frameMeasure Gamma.val)≠⊤ := ne_top_of_le_ne_top habs
        (lintegral_mono (quotientRawTupleValue_mono Gamma R j _ _
          (fun a=>ENNReal.ofReal_le_ofReal (le_abs_self (f a)))))
  have hni : (∫⁻ fr, quotientRawTupleValue Gamma R j (fun a=>ENNReal.ofReal (-f a)) fr
      ∂frameMeasure Gamma.val)≠⊤ := ne_top_of_le_ne_top habs
        (lintegral_mono (quotientRawTupleValue_mono Gamma R j _ _
          (fun a=>ENNReal.ofReal_le_ofReal (neg_le_abs (f a)))))
  have hIp:=integrable_toReal_of_lintegral_ne_top hp.aemeasurable hpi
  have hIn:=integrable_toReal_of_lintegral_ne_top hn.aemeasurable hni
  refine ⟨?_,?_,hIp.sub hIn,?_⟩
  · rw [actualFibre_eq_frame Gamma R j _ hf.ennreal_ofReal]
    exact hpi
  · rw [actualFibre_eq_frame Gamma R j (fun a=>ENNReal.ofReal (-f a)) hf.neg.ennreal_ofReal]
    exact hni
  · unfold signedFibre signedFrameValue
    rw [integral_sub hIp hIn,integral_toReal hp.aemeasurable (ae_lt_top hp hpi),
      integral_toReal hn.aemeasurable (ae_lt_top hn hni)]
    rw [actualFibre_eq_frame Gamma R j (fun a=>ENNReal.ofReal (f a)) hf.ennreal_ofReal,
      actualFibre_eq_frame Gamma R j (fun a=>ENNReal.ofReal (-f a)) hf.neg.ennreal_ofReal]

/-- NN counterpart of the already proved same-source signed identity. -/
theorem actualFibre_eq_canonical_native (Gamma : CoreGroup) (l : SL2Lift Gamma.val.val.group)
    (hfg : Gamma.val.val.group.FG) (hnc : ¬IsCyclic Gamma.val.val.group)
    (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f) :
    actualFibre R j f Gamma=
      ∫⁻ fr, quotientTupleSum Gamma.val R j
        (relativeCoreSubset (FGCore.coreSurface Gamma.val.val.group l hfg hnc) Gamma.val j)
        (relativeCoreSubset_invariant (FGCore.coreSurface Gamma.val.val.group l hfg hnc)
          (finitely_generated_core_regularity Gamma.val l hfg hnc)
          (finitely_generated_core_domain_source Gamma.val l hfg hnc) Gamma.val
          (finitely_generated_core_sourceDeck Gamma.val l hfg hnc) j) f fr ∂frameMeasure Gamma.val := by
  let N:=FGCore.coreSurface Gamma.val.val.group l hfg hnc
  let hN:=finitely_generated_core_regularity Gamma.val l hfg hnc
  let hCore:=finitely_generated_core_domain_source Gamma.val l hfg hnc
  have he:=supportCoordinateFibre_eq_source_quotient_fibre N hN hCore (by exact Gamma.property) R j f hf
  have hc:=canonical_source_core_eq Gamma l hfg hnc
  have hg : sourceGroup N hN=Gamma.val := congrArg Subtype.val hc
  change actualFibre R j f (sourceCoreGroup N hN hCore (by exact Gamma.property))=_ at he
  rw [hc] at he
  let J:=fun d : {Delta : SurfaceGroup // sourceDeck N=Delta.val.group} =>
    ∫⁻ fr, quotientTupleSum d.val R j (relativeCoreSubset N d.val j)
      (relativeCoreSubset_invariant N hN hCore d.val d.property j) f fr ∂frameMeasure d.val
  have hp : (⟨sourceGroup N hN,rfl⟩ : {Delta : SurfaceGroup // sourceDeck N=Delta.val.group})=
      ⟨Gamma.val,finitely_generated_core_sourceDeck Gamma.val l hfg hnc⟩ := Subtype.ext hg
  have heJ : actualFibre R j f Gamma=J ⟨sourceGroup N hN,rfl⟩ := he
  exact heJ.trans (congrArg J hp)
end WP.V5.SignedWP
