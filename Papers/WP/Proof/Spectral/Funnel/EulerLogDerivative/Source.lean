import Papers.WP.Proof.Spectral.Funnel.EulerLogDerivative.Repetitions
import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.SourceTargets

/-! The actual analytically continued Z has the genuine source oriented
primitive/power logarithmic derivative on Re>1. This is an OWN derivative
identity, not an analytic prior or a finite-area heat specialization. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.EulerDerivative
open WP.V5.Task2.CriticalMoving.Next WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Spectral ModelZeta FunnelCompact PrimitiveBlocks Set Filter Complex
open scoped _root_.Topology

/-- Any correctly Euler-normalized actual continuation has this same
logarithmic derivative. No independent orbital/derivative identity is assumed. -/
theorem actual_zeta_logDeriv_eq_dirichlet (Z : Waist → ℂ → ℂ)
    (hZ : ActualZetaContinuation Z) (s : Waist) (z : ℂ) (hz : 1 < z.re) :
    logDeriv (Z s) z = actualDirichletSeries s z := by
  have he : Z s =ᶠ[𝓝 z] actualEulerProduct s := by
    filter_upwards [(rightHalfPlane_isOpen 1).mem_nhds hz] with w hw
    exact (hZ s).2 w hw
  exact (logDeriv_congr_nhds he).self_of_nhds.trans
    (actual_euler_logDeriv_eq_dirichlet s z hz)

/-- Literal original ORIENTED primitive class sum, every nu>=1 and the
source 1/(2sinh) factor. The true absolute sum legitimizes both reindexings. -/
theorem actual_zeta_logDeriv_eq_orbital_source (Z : Waist → ℂ → ℂ)
    (hZ : ActualZetaContinuation Z) (s : Waist) (z : ℂ) (hz : 1 < z.re) :
    logDeriv (Z s) z =
      ∑' p : WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s), ∑' n : ℕ,
        let x := WP.Geometry.ActualOrientedPrimitive.length (actualFunnelGroup s) p
        let u := ((n + 1 : ℕ) : ℝ) * x
        (x : ℂ) * Complex.exp (-((z - 1 / 2) * (u : ℂ))) / (2 * (Real.sinh (u / 2) : ℂ)) := by
  rw [actual_zeta_logDeriv_eq_dirichlet Z hZ s z hz]
  unfold actualDirichletSeries
  rw [((actual_complex_dirichlet_absolutely_convergent s z hz).of_norm).tsum_prod]
  apply tsum_congr
  intro p
  exact tsum_congr (fun n => actual_complex_term_eq_orbital_laplace z s (p, n))

end WP.V5.Spectral.EulerDerivative
