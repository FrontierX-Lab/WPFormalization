import Papers.WP.Proof.Local.AngularTruncatedMean
import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedCutProduct.CutSum

/-! Truncation stabilizes at the first actual cut and returns the literal sum. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ENNReal ENat
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

open FixedCutProduct StationaryNoncoboundary
open RootCone SourceTail ProbabilityTheory
open WP.V5.Brownian.SpineCut

theorem keepBeforeHalf_of_valid (f : Trajectory → ℝ) (ω : Trajectory)
    {θ : ℝ} (hs : ValidStep θ (ω 0)) :
    keepBeforeHalf f (nextAngle (ω 0)) (shiftTrajectory ω) =
      if continuationType (ω 0) ≤ Real.pi/2 ∧
        Real.pi/2 ≤ finiteType (ω 1) + continuationType (ω 1)
      then 0 else f (shiftTrajectory ω) := by
  classical
  rw [keepBeforeHalf,nextAngle_valid hs]
  change (if continuationType (ω 0) ≤ Real.pi/2 then
    (trajectoryCone (Real.pi/2))ᶜ.indicator f (shiftTrajectory ω) else f (shiftTrajectory ω)) = _
  simp only [indicator,mem_compl_iff,trajectoryCone,mem_ofPred_eq,closedStepCone,shiftTrajectory]
  split_ifs <;> simp_all

theorem earliestCut_shift {ω : Trajectory} {k : ℕ} (hk : ω ∈ earliestCutEvent (k + 1)) :
    shiftTrajectory ω ∈ earliestCutEvent k := by
  refine ⟨?_,hk.2⟩
  intro i hi
  exact hk.1 (i+1) (by omega)

theorem truncatedReward_stable (e : ℝ) (k n : ℕ) (ω : Trajectory)
    (hv : ∀ i, ∃ θ, ValidStep θ (ω i)) (hk : ω ∈ earliestCutEvent k) (hn : k < n) :
    truncatedReward e n ω = ∑ i ∈ Finset.range (k + 1), angularStep e (ω i) := by
  induction k generalizing n ω with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨θ,hθ⟩ := hv 0
      rw [truncatedReward,extendReward]
      dsimp only
      rw [keepBeforeHalf_of_valid _ _ hθ,ite_eq_left hk.2]
      simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨θ,hθ⟩ := hv 0
      rw [truncatedReward,extendReward]
      dsimp only
      have hh : ¬(continuationType (ω 0) ≤ Real.pi/2 ∧
          Real.pi/2 ≤ finiteType (ω 1) + continuationType (ω 1)) := hk.1 0 (by omega)
      rw [keepBeforeHalf_of_valid _ _ hθ,ite_eq_right hh,
        ih n (shiftTrajectory ω) (fun i => hv (i+1)) (earliestCut_shift hk) (by omega),
        Finset.sum_range_succ' (fun i => angularStep e (ω i)) (k + 1),add_comm]
      rfl

theorem firstAngularCut_lower {x : SpineType} {w : Spine x.val} {k : ℕ}
    (hk : w.val ∈ earliestCutEvent k) : (k : ℕ∞) ≤ firstAngularCut x w := by
  classical
  apply le_iInf
  intro i
  split_ifs with hc
  · exact_mod_cast le_of_not_gt (fun hi => hk.1 i hi hc)
  · exact le_top

end WP.V5.Brownian.BC.StationaryLabelPair
