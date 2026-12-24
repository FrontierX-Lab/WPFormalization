import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftQuotientBallTransfer.Actual
import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.CriticalSizeConditioning

/-! The literal original marked Code is strict almost surely under the
actual finite law. No separate strict-code/source-realization field. -/
noncomputable section
namespace WP.V5.Brownian.BC.GraftQuotientBallTransfer
open MeasureTheory Common VertexRoot FiniteUniformRootMark FiniteAnySidePriorProposal
open RootPrefixGluing RootPrefixGeometry PhysicalLabelCutoff SourceConstruction
open WP.V5.Brownian.BC.Geometry

lemma actual_markedCodeLaw_ae_strict (θ : ℝ) (hθ : θ ∈ Set.Ico 0 Real.pi) (N : ℕ) (hN : 0<N) :
    ∀ᵐ q ∂markedCodeLaw θ N,StrictAdmissible θ (forgetMark q).1 (forgetMark q).2 := by
  have hs : ∀ᵐ t ∂(markedCodeLaw θ N).map forgetMark,StrictAdmissible θ t.1 t.2 := by
    rw [markedCodeLaw_forget]
    rw [←CriticalNormalization.actual_fixedSize_is_critical_conditioning θ hθ N hN]
    unfold ProbabilityTheory.cond
    exact Measure.ae_smul_measure (ae_restrict_of_ae (criticalTreeMeasure_ae_strict θ)) _
  exact ae_of_ae_map measurable_forgetMark.aemeasurable hs

lemma actual_joined_code_ae_strict (μ : Measure CodeJoined) (N : ℕ) (hN : 0<N)
    (hcode : μ.map (fun p => p.1.1.1)=markedCodeLaw 0 N) :
    ∀ᵐ p ∂μ,StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2 := by
  have hs : ∀ᵐ q ∂μ.map (fun p => p.1.1.1),StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2 := by
    rw [hcode]
    exact actual_markedCodeLaw_ae_strict 0 ⟨le_rfl,Real.pi_pos⟩ N hN
  exact ae_of_ae_map measurable_fst.fst.fst.aemeasurable hs

end WP.V5.Brownian.BC.GraftQuotientBallTransfer
