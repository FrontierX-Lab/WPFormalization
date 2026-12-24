import Papers.WP.Proof.Local.CyclicTupleUnfolding.SignedIntegral
import Papers.WP.Proof.Local.FrameConjugacy.Measure
import Papers.WP.Proof.Local.SupportFibreConjugacy.Configuration

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Stage1.CyclicUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FixedTuple WP.V5.Local.TupleIntegral
open WP.V5.Local.FrameConjugacy WP.V5.Local.SupportFibreConjugacy WP.V5.Local.CarrierIntegrability

variable (Gamma Delta : SurfaceGroup) (C : PSL2)
  (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Delta.val.group)
include C hC

/-- Fixed whole-group conjugacy keeps the EXACT original finite tuple
statistic. No class-function invariance is required of the tuple test. -/
theorem univ_tupleSum_conjugacy (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (x : PSL2) :
    tupleSum Delta R j univ f (C*x)=tupleSum Gamma R j univ f x := by
  rw [tupleSum_eq_finite,tupleSum_eq_finite]
  simp only [Set.mem_univ,ite_true]
  rw [framedConfiguration_conjugacy Gamma Delta C hC]

theorem univ_quotientTupleSum_conjugacy (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (fr : FrameBundle Gamma) :
    quotientTupleSum Delta R j univ (univ_tuple_invariant Delta j) f (frameMap Gamma Delta C hC fr)=
      quotientTupleSum Gamma R j univ (univ_tuple_invariant Gamma j) f fr := by
  induction fr using Quotient.inductionOn with
  | h x => exact univ_tupleSum_conjugacy Gamma Delta C hC R j f x

/-- Universal-model comparisons may use this actual fixed-frame transfer;
infinite coarea is allowed and the literal unnormalized Haar measures remain. -/
theorem univ_frame_lintegral_conjugacy (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ fr, quotientTupleSum Gamma R j univ (univ_tuple_invariant Gamma j) f fr ∂frameMeasure Gamma)=
      ∫⁻ fr, quotientTupleSum Delta R j univ (univ_tuple_invariant Delta j) f fr ∂frameMeasure Delta := by
  have mp := actual_frameMap_measurePreserving Gamma Delta C hC
  have hMeas := measurable_quotientTupleSum Delta R j univ (univ_tuple_invariant Delta j) f hf
  calc
    _ = ∫⁻ fr, quotientTupleSum Delta R j univ (univ_tuple_invariant Delta j) f
        (frameMap Gamma Delta C hC fr) ∂frameMeasure Gamma :=
      lintegral_congr (fun fr => (univ_quotientTupleSum_conjugacy Gamma Delta C hC R j f fr).symm)
    _ = _ := by
      have hh := lintegral_map (μ:=frameMeasure Gamma) hMeas mp.measurable
      rw [mp.map_eq] at hh
      exact hh.symm

theorem univ_signedQuotientTupleSum_conjugacy (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ) (fr : FrameBundle Gamma) :
    signedQuotientTupleSum Delta R j univ (univ_tuple_invariant Delta j) f (frameMap Gamma Delta C hC fr)=
      signedQuotientTupleSum Gamma R j univ (univ_tuple_invariant Gamma j) f fr := by
  unfold signedQuotientTupleSum
  rw [univ_quotientTupleSum_conjugacy Gamma Delta C hC,
    univ_quotientTupleSum_conjugacy Gamma Delta C hC]

theorem univ_frame_signed_integral_conjugacy (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ) (hf : Measurable f) :
    (∫ fr, signedQuotientTupleSum Gamma R j univ (univ_tuple_invariant Gamma j) f fr ∂frameMeasure Gamma)=
      ∫ fr, signedQuotientTupleSum Delta R j univ (univ_tuple_invariant Delta j) f fr ∂frameMeasure Delta := by
  have mp := actual_frameMap_measurePreserving Gamma Delta C hC
  have hMeas : Measurable (signedQuotientTupleSum Delta R j univ (univ_tuple_invariant Delta j) f) :=
    ((measurable_quotientTupleSum Delta R j univ (univ_tuple_invariant Delta j) _ hf.ennreal_ofReal).ennreal_toReal).sub
      ((measurable_quotientTupleSum Delta R j univ (univ_tuple_invariant Delta j) _ hf.neg.ennreal_ofReal).ennreal_toReal)
  calc
    _ = ∫ fr, signedQuotientTupleSum Delta R j univ (univ_tuple_invariant Delta j) f
        (frameMap Gamma Delta C hC fr) ∂frameMeasure Gamma :=
      integral_congr_ae (Filter.Eventually.of_forall
        (fun fr => (univ_signedQuotientTupleSum_conjugacy Gamma Delta C hC R j f fr).symm))
    _ = _ := by
      have hh := integral_map_of_stronglyMeasurable (μ:=frameMeasure Gamma) mp.measurable hMeas.stronglyMeasurable
      rw [mp.map_eq] at hh
      exact hh.symm

end WP.V5.Stage1.CyclicUnfold
