import Papers.WP.Proof.Spectral.CriticalMatching.Trials.LiftLinearity
import Papers.WP.Proof.Geometry.ActualCollisionCoreEscape.Area

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ActualSmoothL2
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Actual quotient area, not a freely chosen full-support measure. -/
theorem actual_area_open_positive : (ActualPDE.surfaceArea Γ).IsOpenPosMeasure := by
  constructor
  intro U hU hne
  have hpos:=WP.V5.Stage1.CollisionCoreEscape.actual_open_projection_area_positive Γ
    (OrbitSurface.projection Γ ⁻¹' U) (hU.preimage (OrbitSurface.continuous_projection Γ))
    (hne.preimage (OrbitSurface.projection_surjective Γ))
  rw [Set.image_preimage_eq _ (OrbitSurface.projection_surjective Γ)] at hpos
  exact ne_of_gt hpos

/-- The original upstairs smoothness descends through the actual quotient. -/
theorem original_smooth_continuous (f:ActualPDE.Surface Γ→ℂ)
    (hf:ActualPDE.IsSmoothSquareIntegrable Γ f) : Continuous f := by
  apply (OrbitSurface.continuous_iff Γ f).mpr
  have hc:=hf.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
    (fun z:ℍ=>z.im_pos)
  convert hc using 1
  funext z
  change f (OrbitSurface.projection Γ z)=ActualPDE.zeroExtendedLift Γ f (z:ℂ)
  unfold ActualPDE.zeroExtendedLift
  rw [dite_eq_left (show 0 < (z:ℂ).im from z.im_pos)]

/-- Smooth representatives are pointwise unique on the SAME surface.
This is what allows genuine raw conjugation/linear-space transport. -/
theorem original_smooth_eq_of_ae (f g:ActualPDE.Surface Γ→ℂ)
    (hf:ActualPDE.IsSmoothSquareIntegrable Γ f)
    (hg:ActualPDE.IsSmoothSquareIntegrable Γ g)
    (hfg:f=ᵐ[ActualPDE.surfaceArea Γ]g) : f=g := by
  let : (ActualPDE.surfaceArea Γ).IsOpenPosMeasure:=actual_area_open_positive Γ
  exact Measure.eq_of_ae_eq hfg (original_smooth_continuous Γ f hf) (original_smooth_continuous Γ g hg)
end WP.V5.Spectral.ActualSmoothL2
