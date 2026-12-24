import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCapSmooth

/-! The smooth correction to the cap square is integrable at every radius. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Weak.Annuli Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)


set_option maxHeartbeats 700000 in
-- Keep the chart and all three evaluated forms on the same real model.
theorem fade_cap_integrable (ε δ : ℝ) (l : b₀) : Integrable (K.fadeCap ε δ l) := by
  let P := ContinuousLinearMap.compContinuousAlternatingMapCLM
    ℝ V ℂ ℝ (Fin 1) realChernCoefficient
  have hi : ((V₀).piece l).realSupport ⊆ (Y₀).chart (i₀ l) :=
    fun _ hy => ((V₀).piece l).inside hy
  have hA : ContinuousOn (K.capCurv ε (i₀ l)) ((V₀).piece l).realSupport :=
    ((((localized hr t ε).curvature.property.1 (i₀ l)).continuousOn.const_smul a).neg).mono hi
  have hB : ContinuousOn (K.chartCorrection ε (i₀ l)) ((V₀).piece l).realSupport :=
    ((P.continuous.comp_continuousOn
      ((localized hr t ε).smooth (i₀ l)).continuousOn).const_smul a).mono hi
  have hξ : ContinuousOn (fderiv ℝ (K.radialCut δ (i₀ l))) ((V₀).piece l).realSupport :=
    fun _ hy => ((K.radial_smooth δ (hi hy)).continuousAt_fderiv (by simp)).continuousWithinAt
  unfold fadeCap
  simp only [K.fade_cap_sum, Finset.mul_sum]
  refine integrable_finsetSum _ fun j _ => ?_
  simp_rw [mul_left_comm _ (probeWeight a 1 j)]
  exact (K.smooth_flux_integrable l (hA.const_smul (positiveNode a j / a))
    (hB.const_smul (positiveNode a j / a)) hξ).const_mul (probeWeight a 1 j)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
