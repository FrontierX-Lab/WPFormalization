import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryPath.Trajectory

/-! Actual full-state marginal at every time, not merely angle stationarity. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Preorder
namespace WP.V5.Brownian.BC.StationaryPath
open Common SpineKernel StationaryLabelPair StationaryNoncoboundary StationaryFullStep
open WP.Probability.SpineClassicalProposal

lemma stationaryRawLaw_eval_zero :
    stationaryRawLaw.map (fun ω => ω 0)=stationaryStepLaw := by
  have hk : (Kernel.traj SourceConstruction.historyKernel 0).map (fun ω : Trajectory => ω 0) =
      Kernel.deterministic (fun p : Finset.Iic 0 → SpineStep => p ⟨0,by simp⟩)
        (measurable_pi_apply (⟨0,by simp⟩ : Finset.Iic 0)) := by
    have he : (fun ω : Trajectory => ω 0) =
        (fun p : Finset.Iic 0 → SpineStep => p ⟨0,by simp⟩) ∘ frestrictLe 0 := rfl
    rw [he,Kernel.map_comp_right _ (measurable_frestrictLe 0) (measurable_pi_apply _),
      Kernel.traj_map_frestrictLe,Kernel.partialTraj_self,Kernel.id]
    rw [Kernel.deterministic_map measurable_id (measurable_pi_apply _)]
    rfl
  rw [stationaryRawLaw,checkedTrajectoryLaw_eq,Kernel.trajMeasure,Measure.map_comp _ _ (measurable_pi_apply 0),hk,
    Measure.deterministic_comp_eq_map,Measure.map_map (measurable_pi_apply _)
      (MeasurableEquiv.piUnique _).symm.measurable]
  change stationaryStepLaw.map (fun s : SpineStep => s)=_
  exact Measure.map_id

lemma leftShift_iterate_eval (n k : ℕ) (ω : Trajectory) :
    (leftShift^[n]) ω k=ω (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [leftShift,ih,Nat.add_assoc,Nat.add_comm 1 n]

lemma actual_eval_preserving (n : ℕ) :
    MeasurePreserving (fun ω : Trajectory => ω n) stationaryRawLaw stationaryStepLaw := by
  have h0 : MeasurePreserving (fun ω : Trajectory => ω 0) stationaryRawLaw stationaryStepLaw :=
    ⟨measurable_pi_apply 0,stationaryRawLaw_eval_zero⟩
  have hn := h0.comp (actual_stationary_raw_shift_preserving.iterate n)
  simpa only [Function.comp_def,leftShift_iterate_eval,Nat.zero_add] using hn

theorem actual_stationary_full_step_marginal (n : ℕ) :
    stationaryRawLaw.map (fun ω => ω n)=stationaryStepLaw :=
  (actual_eval_preserving n).map_eq

end WP.V5.Brownian.BC.StationaryPath
