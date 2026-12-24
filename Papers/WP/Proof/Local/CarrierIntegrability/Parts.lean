import Papers.WP.Proof.Local.CarrierIntegrability.SignedObservable

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical ENNReal
namespace WP.V5.Local.CarrierIntegrability
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FixedTuple WP.V5.Local.TupleIntegral

lemma quotientTupleSum_mono (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (S : Set (PrimitiveDeckTuple Gamma j)) (hS : ConjugationInvariant Gamma j S)
    (f g : (Fin j → PSL2) → ℝ≥0∞) (hfg : ∀ a, f a≤g a) (fr : FrameBundle Gamma) :
    quotientTupleSum Gamma R j S hS f fr≤quotientTupleSum Gamma R j S hS g fr := by
  induction fr using Quotient.inductionOn with
  | h x =>
    change tupleSum Gamma R j S f x≤tupleSum Gamma R j S g x
    rw [tupleSum_eq_finite,tupleSum_eq_finite]
    apply Finset.sum_le_sum
    intro t _ht
    split_ifs
    · exact hfg _
    · rfl

/-- Positive/negative-part integration for the LITERAL signed actual tuple
observable. The absolute-integral premise is a generic analytic bridge;
source corollaries discharge it from actual area and uniform primitive count. -/
theorem signed_integral_parts (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (S : Set (PrimitiveDeckTuple Gamma j)) (hS : ConjugationInvariant Gamma j S)
    (f : (Fin j → PSL2) → ℝ) (hf : Measurable f) (mu : Measure (FrameBundle Gamma))
    (hAbs : (∫⁻ fr, quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal |f a|) fr ∂mu)≠⊤) :
    Integrable (signedQuotientTupleSum Gamma R j S hS f) mu ∧
      (∫ fr, signedQuotientTupleSum Gamma R j S hS f fr ∂mu)=
        (∫⁻ fr, quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal (f a)) fr ∂mu).toReal-
        (∫⁻ fr, quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal (-f a)) fr ∂mu).toReal := by
  have hp : Measurable (quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal (f a))) :=
    measurable_quotientTupleSum Gamma R j S hS _ hf.ennreal_ofReal
  have hn : Measurable (quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal (-f a))) :=
    measurable_quotientTupleSum Gamma R j S hS _ hf.neg.ennreal_ofReal
  have hpi : (∫⁻ fr, quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal (f a)) fr ∂mu)≠⊤ :=
    ne_top_of_le_ne_top hAbs (lintegral_mono (quotientTupleSum_mono Gamma R j S hS _ _
      (fun a => ENNReal.ofReal_le_ofReal (le_abs_self (f a)))))
  have hni : (∫⁻ fr, quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal (-f a)) fr ∂mu)≠⊤ :=
    ne_top_of_le_ne_top hAbs (lintegral_mono (quotientTupleSum_mono Gamma R j S hS _ _
      (fun a => ENNReal.ofReal_le_ofReal (neg_le_abs (f a)))))
  have hIp := integrable_toReal_of_lintegral_ne_top hp.aemeasurable hpi
  have hIn := integrable_toReal_of_lintegral_ne_top hn.aemeasurable hni
  refine ⟨hIp.sub hIn,?_⟩
  change (∫ fr, (quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal (f a)) fr).toReal-
      (quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal (-f a)) fr).toReal ∂mu)=_
  rw [integral_sub hIp hIn,integral_toReal hp.aemeasurable (ae_lt_top hp hpi),
    integral_toReal hn.aemeasurable (ae_lt_top hn hni)]

end WP.V5.Local.CarrierIntegrability
