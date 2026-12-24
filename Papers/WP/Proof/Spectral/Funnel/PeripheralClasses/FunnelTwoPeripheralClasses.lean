import Papers.WP.Proof.Spectral.Funnel.PeripheralClasses.ConjugatePeripheralSystem
import Papers.WP.Proof.Spectral.Funnel.MarkedTwoCusp.MarkedTwoCuspConjugacy

/-! The ACTUAL literal source group has a complete two-element parabolic
class catalogue. This is a conclusion, not a source field named cusp count. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.MixedPeripheralProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Spectral WP.V5.Spectral.MarkedTwoCuspProof WP.V5.Spectral.FunnelPingPongProof

theorem funnel_two_peripheral_classes (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) (x : Fin 1→ℝ) (hx : ∀ i,0<x i)
    (rho : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths 2 x)) :
    Nonempty (PeripheralSystem (sourceParabolicAtWaist (x 0) (hx 0)) 2) := by
  obtain ⟨C,hC,_⟩ := marked_two_cusp_conjugacy R P pants x hx rho
  exact ⟨conjugatePeripheralSystem (mixedTwoCuspPeripheral rho (hx 0)) C hC⟩

end WP.V5.Spectral.MixedPeripheralProof
