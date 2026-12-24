import Papers.WP.Proof.Spectral.Targets.HeckeModelIntensity
import Papers.WP.Proof.Spectral.Funnel.PingPong.SourceFunnelGroup

/-! A pure adapter to the OLD LITERAL SL funnel subgroup. The original
coherent-lift equivalence is transported along its already proved group
identity; no operator, beta, exponent or source field is chosen. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups

def literalWaistLift (s : Waist) : SL2Lift (sourceParabolicAtWaist s.val s.property).val.group where
  group := actualFunnelGroup s
  equivalence := (MulEquiv.subgroupCongr
    (show actualFunnelGroup s=(sourceCoherentLiftAtWaist s.val s.property).group from
      (sourceCoherentLiftAtWaist_group s.val s.property).symm)).trans
        (sourceCoherentLiftAtWaist s.val s.property).equivalence
  projects a := (sourceCoherentLiftAtWaist s.val s.property).projects
    ((MulEquiv.subgroupCongr
      (show actualFunnelGroup s=(sourceCoherentLiftAtWaist s.val s.property).group from
        (sourceCoherentLiftAtWaist_group s.val s.property).symm)) a)

lemma literalWaistLift_group (s : Waist) : (literalWaistLift s).group=actualFunnelGroup s := rfl

end WP.V5.Spectral.FunnelEnergyProof
