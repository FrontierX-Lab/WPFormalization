import Papers.WP.Proof.Spectral.Funnel.IntegratedAnalytic.Orbital
import Papers.WP.Proof.Spectral.Funnel.EulerLogDerivative.Source

/-! Exact paper A(z), using the SAME actual Euler-normalized Z, not an
arbitrary orbital field or an assumed Laplace transform. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.IntegratedAnalytic
open MeasureTheory Set Filter Complex ModelZeta FunnelLaplace FunnelCompact FunnelWaistBorel
open WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology

def zetaIntegrand (Z : Waist → ℂ → ℂ) (z : ℂ) (s : ℝ) : ℂ :=
  if hs : 0 < s then (waistWeight s : ℂ) * logDeriv (Z ⟨s, hs⟩) z else 0

def actualA (Z : Waist → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), zetaIntegrand Z z s

lemma zeta_integrand_eq_orbital (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z)
    (z : ℂ) (hz : 1 < z.re) : zetaIntegrand Z z = orbitalIntegrand z := by
  funext s
  by_cases hs : 0 < s
  · dsimp [zetaIntegrand, orbitalIntegrand]
    rw [dite_eq_left hs, EulerDerivative.actual_zeta_logDeriv_eq_dirichlet Z hZ ⟨s, hs⟩ z hz,
      actual_dirichlet_eq_original_orbital ⟨s, hs⟩ z hz]
  · dsimp [zetaIntegrand, orbitalIntegrand, complexOrbital]
    rw [dite_eq_right hs, dite_eq_right hs, mul_zero]

/-- Absolute convergence of the ORIGINAL w(s) Z_s'/Z_s integral on all
positive waists, including pinching0 and the unbounded waist tail. -/
theorem actual_A_absolutely_integrable (Z : Waist → ℂ → ℂ)
    (hZ : ActualZetaContinuation Z) (z : ℂ) (hz : 1 < z.re) :
    IntegrableOn (zetaIntegrand Z z) (Ioi 0) := by
  rw [zeta_integrand_eq_orbital Z hZ z hz]
  exact original_weighted_orbital_integrable z hz

lemma actual_A_eq_geometric (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z)
    (z : ℂ) (hz : 1 < z.re) : actualA Z z = geometricA z := by
  unfold actualA geometricA
  rw [zeta_integrand_eq_orbital Z hZ z hz]

/-- Full source holomorphy of A(z), derived from actual geometric
absolute bounds and the proved Euler identity. No desired analytic result
or geometric asymptotic is present among the premises. -/
theorem actual_A_analytic (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z) :
    AnalyticOnNhd ℂ (actualA Z) (rightHalfPlane 1) := by
  exact (analyticOnNhd_congr (rightHalfPlane_isOpen 1)
    (fun z hz => actual_A_eq_geometric Z hZ z hz)).2 geometric_A_analytic

end WP.V5.Spectral.IntegratedAnalytic
