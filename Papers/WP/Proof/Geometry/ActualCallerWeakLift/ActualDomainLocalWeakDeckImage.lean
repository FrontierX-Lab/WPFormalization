import Papers.WP.Proof.Geometry.ActualDomainWeakDensity.ActualDomainWeakCovariance

/-! Local actual-domain weak derivatives transport to every REAL deck image
of the same open patch. The quotient function is unchanged by the original
deck action; no globally existing gradient is presupposed. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel ConvexDomain

theorem actual_domain_local_weak_deck_image (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (C : Set ℍ) (hInv : Invariant Gamma C) (hI : (interior C).Nonempty)
    (U : Space Gamma C → ℂ) (Omega : Set Plane) (hO : IsOpen Omega)
    (hupper : Omega ⊆ upperPlane) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn Omega (domainPlaneLift Gamma C hI U) gx gy) (gamma : Gamma) :
    WeakGradientOn (framedOpenSet (gamma : SL(2, ℝ)) Omega)
      (domainPlaneLift Gamma C hI U)
      (moebiusWeakGradientX (gamma : SL(2, ℝ)) gx gy)
      (moebiusWeakGradientY (gamma : SL(2, ℝ)) gx gy) := by
  have h := actual_moebius_weakGradient_transport (gamma : SL(2, ℝ)) hO hupper
    (domainPlaneLift Gamma C hI U) gx gy hw
  apply weakGradientOn_congr_function (isOpen_framedOpenSet _ hO).measurableSet ?_ h
  intro p hp
  exact actual_domain_lift_deck_invariant Gamma C hInv hI U gamma⁻¹ hp.1

end WP.V5.Stage1.FermiCollar
