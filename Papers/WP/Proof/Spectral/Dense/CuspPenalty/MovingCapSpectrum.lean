import Papers.WP.Proof.Spectral.Dense.CuspPenalty.MovingCapMinmax
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.MovingCapResidual

/-! The exceptional set consists of a shortage of eligible waists or a strictly
nested pair. Its complement gives the prefix required for residuality. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.DenseGeometry
open WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.Probability WP.V5.DenseShifts WP.V5.DenseCapCount
open WP.V5.Stage1.DenseCuspZero WP.V5.Local.BorderedSource WP.V5.DenseScales
open WP.V5.Stage1.PruningCapScoreComparison
universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
  (hG : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hG)

include Cuts Reg in
/-- The physical threshold is the ratio of the length cutoff and the moving
cap size. Each positive rank requires one extra test for the constants. -/
theorem source_initial_residuality_of_moving_caps
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) (Slices : ClassicalBorderedSlices W)
    {b : ℝ} (hb : 0 < b) (hSmall : b * Real.exp 1 < 2 * Real.sinh (1 / 4))
    (n : ℕ → ℕ) (hn : DenseGrowth n) (j : ℕ) (K L : ℕ → ℝ)
    (hK : Tendsto K atTop atTop) (hL : Tendsto L atTop (𝓝 0))
    (hLp : ∀ᶠ g in atTop, 0 < L g)
    (hTail : Tendsto (fun g => (n g : ℝ) ^ 2 / Real.sqrt (g : ℝ) * (L g / K g) ^ 3 +
      (L g / K g) / Real.sqrt (n g : ℝ)) atTop (𝓝 0))
    (hFail : Tendsto (fun g => wpProbability G g (n g)
      {X | (movingCaps K L (H := H) X).card < j + 1 ∨
        (movingNestedPairs K L (H := H) X).card ≠ 0}) atTop (𝓝 0)) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | ¬ sourceResidualInitialLevels A T AC B W hG g (n g) j X}) atTop (𝓝 0) := by
  have ht : Tendsto (fun g => L g / K g) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using hL.mul hK.inv_tendsto_atTop
  have htp : ∀ᶠ g in atTop, 0 < L g / K g := by
    filter_upwards [hLp, hK.eventually_gt_atTop 0] with g hl hk
    exact div_pos hl hk
  refine source_moving_initial_residuality A T AC B W hG Reg RG MI Slices
    hb hSmall n hn j (fun g => L g / K g) ht htp hTail
    (fun g => {X | (movingCaps K L (H := H) X).card < j + 1 ∨
      (movingNestedPairs K L (H := H) X).card ≠ 0}) hFail ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2,
    hK.eventually_ge_atTop 4, hLp, hL.eventually_lt_const movingCapCutoff_pos]
    with g hg hng hk hl hcut
  intro hs X hX
  exact source_moving_caps_minmax A T AC Cuts B W hG C K L g (n g) hg hng hk hl hcut.le
    hs X j (le_of_not_gt fun hx => hX (Or.inl hx)) (not_not.mp fun hx => hX (Or.inr hx))

end WP.V5.DenseGeometry
