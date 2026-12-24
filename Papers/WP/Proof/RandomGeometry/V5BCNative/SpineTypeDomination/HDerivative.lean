import Papers.WP.Proof.RandomGeometry.V5BCNative.CompactCoefficient.Pointwise
import Papers.WP.Proof.Analysis.ActionPositivity

/-! Actual critical Bessel/X derivative for the original BC type function.
This is an OWN identity, not a terminal-tail or domination Source field. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.SpineTypeDomination
open Common

theorem H_hasDerivAt (θ : ℝ) : HasDerivAt H (-2*θ*Fcrit θ) θ := by
  have hq : HasDerivAt (fun t : ℝ => t^2*WP.V5.BC.criticalZ) (2*θ*WP.V5.BC.criticalZ) θ := by
    convert ((hasDerivAt_id θ).pow 2).mul_const WP.V5.BC.criticalZ using 1
    · funext t
      dsimp <;> ring
    · dsimp <;> ring
  have h := (WP.a_hasDerivAt (θ^2*WP.V5.BC.criticalZ)).comp θ hq
  rw [← show WP.V5.BC.criticalH=H from funext legacy_H,←legacy_F θ]
  change HasDerivAt (fun t : ℝ => WP.a (t^2*WP.V5.BC.criticalZ))
    (-2*θ*(-WP.V5.BC.criticalZ*(iteratedDeriv 2 WP.X ((θ^2*WP.V5.BC.criticalZ : ℝ) : ℂ)).re)) θ
  convert h using 1
  · rfl
  · ring

theorem continuous_Fcrit : Continuous Fcrit := by
  rw [← show WP.V5.BC.criticalF=Fcrit from funext legacy_F]
  exact WP.V5.BC.continuous_criticalF

theorem Fcrit_pos_closed (θ : ℝ) (hθ : θ∈Icc 0 Real.pi) : 0<Fcrit θ := by
  rw [←legacy_F]
  exact WP.V5.BC.criticalF_pos θ hθ

end WP.V5.Brownian.BC.SpineTypeDomination
