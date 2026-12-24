import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryRawAdapter.RawPath
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryMaximum.Coboundary

/-! Deterministic exact corrected/raw label identity, including both ends. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.StationaryRawAdapter
open Common SpineKernel StationaryNoncoboundary StationaryPath StationaryMartingale StationaryMaximum
open WP.Probability.SpineClassicalProposal WP.Probability.SpineStepPath

theorem corrected_sum_telescopes (g : SpineType → ℝ) (k : ℕ) (ω : Trajectory) :
    martingaleSum g k ω=trajectoryLabel (leftShift ω) k+
      correctionFamily g k ω-correctionFamily g 0 ω := by
  induction k with
  | zero => simp only [martingaleSum,trajectoryLabel,Finset.sum_range_zero,zero_add,sub_self]
  | succ k ih =>
    have hm : martingaleSum g (k+1) ω=martingaleSum g k ω+pathIncrement g k ω :=
      Finset.sum_range_succ _ _
    have hr : trajectoryLabel (leftShift ω) (k+1)=trajectoryLabel (leftShift ω) k+
        stepLabelIncrement (ω (k+1)) := Finset.sum_range_succ _ _
    rw [hm,hr,ih]
    dsimp only [pathIncrement,chainIncrement,parentProjection,correctedIncrement,correctionFamily]
    ring

theorem corrected_minus_shifted_path (g : SpineType → ℝ) (n : ℕ) (ω : Trajectory) (t : Time) :
    (stepPath (pathIncrement g) n ω).val t-(rawLabelPath n (leftShift ω)).val t=
      (correctionFamily g ⌊((n+1 : ℕ) : ℝ)*t.val⌋₊ ω-correctionFamily g 0 ω)/
        Real.sqrt ((n+1 : ℕ) : ℝ) := by
  rw [stepPath_val,rawLabelPath_val]
  change martingaleSum g ⌊((n+1 : ℕ) : ℝ)*t.val⌋₊ ω/Real.sqrt ((n+1 : ℕ) : ℝ)-
      trajectoryLabel (leftShift ω) ⌊((n+1 : ℕ) : ℝ)*t.val⌋₊/Real.sqrt ((n+1 : ℕ) : ℝ)=_
  rw [corrected_sum_telescopes]
  ring

end WP.V5.Brownian.BC.StationaryRawAdapter
