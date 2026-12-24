import Papers.WP.Proof.Spectral.Huang.GeneralLeadingVolume.GeneralLeadingShiftedVolume
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.LocalLeadingCoefficient

noncomputable section
universe u v
namespace WP.V5.Spectral.GeneralLeadingVolumeProof
open WP WP.External WP.V5.Spectral.RetainedProof
  WP.V5.Spectral.LeadingPantsVolumeProof Filter Finset
open scoped Topology

/-- Actual original Q0 for every fixed genus loss and every genuine delta1
Euler profile. No Q0=Phi assumption or shifted-volume classical leaf is used. -/
theorem general_delta_one_leading_coefficient {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (n H z ell:ℕ)(hp:1 ≤ z+ell)(hdim:z+ell+1=n+2*H)
    (x:Fin ell→ℝ)(hx:∀i,0 ≤ x i) :
    localShiftedCoefficient G n H 1 z ell x 0=
      ∏i:Fin ell,boundaryFactor 0 (x i) := by
  have ht := (general_delta_one_ratio_tendsto G n H z ell hp hdim x hx).comp
    (tendsto_add_atTop_nat 3)
  unfold localShiftedCoefficient
  rw [inverse_limit_coefficient_zero]
  simpa only [Function.comp_def,pow_one,
    show ∀i:ℕ,i+3+H=i+H+3 by omega] using ht.limUnder_eq

end WP.V5.Spectral.GeneralLeadingVolumeProof
