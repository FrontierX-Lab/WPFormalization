import Papers.WP.Proof.Spectral.Funnel.CuspClasses.PeripheralCuspClassEquivalence
import Papers.WP.Proof.Spectral.Funnel.Energy.LiteralWaistLift

/-! Exactly TWO existing actual cusp-region classes on the LITERAL old SL
funnel group. This is derived, not supplied as numerical model metadata. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Spectral WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.MixedPeripheralProof
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicCusps

theorem actual_funnel_cuspClass_card (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) (x : Fin 1→ℝ) (hx : ∀ i,0<x i)
    (rho : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths 2 x)) :
    Nat.card (ParabolicCuspClass (twoParabolicSLGroup (2*Real.cosh (x 0/4))))=2 := by
  obtain ⟨Q⟩ := funnel_two_peripheral_classes R P pants x hx rho
  let l := literalWaistLift ⟨x 0,hx 0⟩
  let : DiscreteTopology l.group := by
    change DiscreteTopology (twoParabolicSLGroup (2*Real.cosh (x 0/4)))
    exact twoParabolicSLGroup_discrete _ (source_waist_parameter_gt_two (x 0) (hx 0))
  let : IsCancelSMul l.group ℍ := by
    change IsCancelSMul (twoParabolicSLGroup (2*Real.cosh (x 0/4))) ℍ
    exact twoParabolicSLGroup_free _ (source_waist_parameter_gt_two (x 0) (hx 0))
  exact actual_cuspClass_card (sourceParabolicAtWaist (x 0) (hx 0)) l Q

end WP.V5.Spectral.ActualCuspCountProof
