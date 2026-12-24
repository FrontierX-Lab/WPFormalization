import Papers.WP.Proof.Probability.V5SpineClassical.PathCoupling
import Papers.WP.Proof.RandomGeometry.V5BCNative.SourceChainDictionary.StrictMinorization

/-! OWN actual application to the SAME complete Source38 full-state chain.
No probability/coupling/result is added as a paper Source field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.SourceGeometricCoupling
open Common SpineKernel StationaryLabelPair StationaryFullStep StationaryPath SourceChainDictionary
open WP.V5.Brownian.TerminalDictionary
open WP.Probability.SpineClassicalProposal

theorem actual_full_source_geometric_coupling : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∀ (θ : SpineType) (S : ClassicalSpineSource θ),
      ∃ Q : Measure (Trajectory×Trajectory), IsProbabilityMeasure Q ∧
        Q.map Prod.fst=S.probability.map Subtype.val ∧ Q.map Prod.snd=stationaryRawLaw ∧
        ∃ T : (Trajectory×Trajectory) → ℕ, Measurable T ∧
          (∀ᵐ p ∂Q, ∀ n : ℕ, T p ≤ n → p.1 n=p.2 n) ∧
          (∀ n : ℕ, Q.real {p | 2*n < T p} ≤ (1-ε)^n) := by
  let := stationaryStepLaw_probability
  obtain ⟨ε,hε,hε1,hminor⟩ := actual_strict_full_state_two_step_doeblin
  refine ⟨ε,hε,hε1,?_⟩
  intro θ S
  obtain ⟨Q,hQ,hfst,hsnd,T,hT,hco,hbound⟩ :=
    WP.Probability.SpineClassical.classical_finite_step_path_coupling
      stationaryStepLaw fullStepKernel actual_fullStepKernel_invariant
      2 (by norm_num) ε hε hε1 hminor (actualStepKernel θ)
  refine ⟨Q,hQ,?_,?_,T,hT,hco,hbound⟩
  · rw [actual_source_full_state_chain,checkedTrajectoryLaw_eq]
    exact hfst
  · rw [actual_stationary_full_state_chain,checkedTrajectoryLaw_eq]
    exact hsnd

end WP.V5.Brownian.BC.SourceGeometricCoupling
