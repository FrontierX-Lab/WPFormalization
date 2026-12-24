import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.SourceTargets
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ModelZeta
open Complex Set Filter
open WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology

/-- The literal Euler product fixes the continued function uniquely on the
whole intended half-plane. Its values elsewhere are not claimed unique. -/
theorem actual_zeta_continuation_unique (Z W : Waist→ℂ→ℂ)
    (hZ : ActualZetaContinuation Z) (hW : ActualZetaContinuation W) (s : Waist) :
    EqOn (Z s) (W s) (rightHalfPlane (1/2)) := by
  have ha := (hZ s).1.analyticOnNhd (rightHalfPlane_isOpen (1/2))
  have hb := (hW s).1.analyticOnNhd (rightHalfPlane_isOpen (1/2))
  have hc : IsPreconnected (rightHalfPlane (1/2)) :=
    (convex_halfSpace_re_gt (r:=1/2)).isPreconnected
  have hpoint : (2:ℂ)∈rightHalfPlane (1/2) := by change (1/2:ℝ)<2;norm_num
  have he : (Z s)=ᶠ[𝓝 (2:ℂ)](W s) := by
    filter_upwards [(rightHalfPlane_isOpen 1).mem_nhds
      (show (2:ℂ)∈rightHalfPlane 1 from by change (1:ℝ)<2;norm_num)] with z hz
    exact ((hZ s).2 z hz).trans ((hW s).2 z hz).symm
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb hc hpoint he

end WP.V5.Spectral.ModelZeta
