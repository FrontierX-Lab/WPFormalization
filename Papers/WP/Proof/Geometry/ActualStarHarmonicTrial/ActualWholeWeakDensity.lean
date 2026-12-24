import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialGlobalH1

/-! The original whole quotient is the existing whole-domain realization.
This literal identification reuses the proved weak-density measurability and
deck invariance; no different surface or arbitrary energy is introduced. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel ConvexDomain

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

omit [IsCancelSMul Gamma ℍ] in
theorem actual_whole_domain_lift (hI : (interior (univ : Set ℍ)).Nonempty)
    (u : OrbitSurface Gamma → ℂ) :
    domainPlaneLift Gamma univ hI (u ∘ univIsometryEquiv Gamma) = planeLift Gamma u := by
  funext p
  unfold domainPlaneLift planeLift WP.V5.Task2.CriticalMoving.ActualPDE.zeroExtendedLift
  split_ifs with hp
  · change u (univIsometryEquiv Gamma (projection Gamma univ (basePoint univ hI) _)) = _
    rw [univ_projection]
  · rfl

theorem actual_whole_plane_interior : planeInterior (univ : Set ℍ) = upperPlane := by
  ext p
  simp only [planeInterior, interior_univ, mem_univ, exists_prop, and_true,
    upperPlane, mem_ofPred_eq]

theorem actual_whole_weak_density_aemeasurable (u : OrbitSurface Gamma → ℂ) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn upperPlane (planeLift Gamma u) gx gy) :
    AEMeasurable (fun z : ℍ => ENNReal.ofReal
      (z.im ^ 2 * (‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2))) volume := by
  have hI : (interior (univ : Set ℍ)).Nonempty := by simp
  have h0 : WeakGradientOn (planeInterior univ)
      (domainPlaneLift Gamma univ hI (u ∘ univIsometryEquiv Gamma)) gx gy := by
    rw [actual_whole_domain_lift, actual_whole_plane_interior]
    exact hw
  have h := actual_domain_weak_density_aemeasurable Gamma univ isClosed_univ hI
    univLocallyGeodesicBoundary (u ∘ univIsometryEquiv Gamma) gx gy h0
  simpa only [indicator_univ] using h

theorem actual_whole_weak_density_deck_invariant (u : OrbitSurface Gamma → ℂ) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn upperPlane (planeLift Gamma u) gx gy) (gamma : Gamma) :
    ∀ᵐ z : ℍ ∂volume,
      ENNReal.ofReal ((gamma • z).im ^ 2 *
        (‖gx ((gamma • z).re, (gamma • z).im)‖ ^ 2 +
          ‖gy ((gamma • z).re, (gamma • z).im)‖ ^ 2)) =
      ENNReal.ofReal (z.im ^ 2 * (‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2)) := by
  have hI : (interior (univ : Set ℍ)).Nonempty := by simp
  have h0 : WeakGradientOn (planeInterior univ)
      (domainPlaneLift Gamma univ hI (u ∘ univIsometryEquiv Gamma)) gx gy := by
    rw [actual_whole_domain_lift, actual_whole_plane_interior]
    exact hw
  have h := actual_domain_weak_density_deck_invariant Gamma univ (fun _ _ _ => mem_univ _)
    hI univLocallyGeodesicBoundary (u ∘ univIsometryEquiv Gamma) gx gy h0 gamma
  simpa only [indicator_univ] using h

end WP.V5.Stage1.FermiCollar
