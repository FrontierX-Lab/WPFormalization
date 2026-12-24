import Papers.WP.Proof.Geometry.ActualFramedCyclicWeak.ActualCyclicLiftWeakGradient
import Papers.WP.Proof.Geometry.ActualNeumannRepresentative.DomainRepresentative

/-! The genuine weak gradient of the original quotient function has the
original deck covariance a.e. Its physical y² density is therefore invariant
a.e. No pointwise-periodic raw representative or energy field is assumed. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel ConvexDomain

theorem actual_plane_interior_deck_maps (Gamma : Subgroup SL(2, ℝ))
    (C : Set ℍ) (hInv : Invariant Gamma C) (gamma : Gamma) :
    MapsTo (moebiusPlane (gamma : SL(2, ℝ))) (planeInterior C) (planeInterior C) := by
  intro p hp
  let Z : ℍ := ⟨⟨p.1, p.2⟩, hp.1⟩
  have hZ : OrbitSurface.projection Gamma Z ∈ interior (imageDomain Gamma C) := by
    change Z ∈ OrbitSurface.projection Gamma ⁻¹' interior (imageDomain Gamma C)
    rw [preimage_interior Gamma C hInv]
    exact hp.2
  have hG : gamma • Z ∈ interior C := by
    rw [← preimage_interior Gamma C hInv]
    change OrbitSurface.projection Gamma (gamma • Z) ∈ interior (imageDomain Gamma C)
    rwa [OrbitSurface.projection_smul]
  change moebiusPlane (gamma : SL(2, ℝ)) (Z.re, Z.im) ∈ planeInterior C
  rw [moebiusPlane_actual]
  exact ⟨((gamma : SL(2, ℝ)) • Z).im_pos, hG⟩

theorem actual_domain_lift_deck_invariant (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (C : Set ℍ) (hInv : Invariant Gamma C) (hI : (interior C).Nonempty)
    (u : Space Gamma C → ℂ) (gamma : Gamma) :
    EqOn (domainPlaneLift Gamma C hI u ∘ moebiusPlane (gamma : SL(2, ℝ)))
      (domainPlaneLift Gamma C hI u) upperPlane := by
  intro p hp
  let Z : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
  change domainPlaneLift Gamma C hI u
    (moebiusPlane (gamma : SL(2, ℝ)) (Z.re, Z.im)) =
      domainPlaneLift Gamma C hI u (Z.re, Z.im)
  rw [moebiusPlane_actual, domainPlaneLift_coords, domainPlaneLift_coords]
  apply congrArg u
  change projection Gamma C (basePoint C hI) (gamma • Z) = projection Gamma C (basePoint C hI) Z
  by_cases hZ : Z ∈ C
  · apply Subtype.ext
    rw [projection_val_of_mem Gamma C (basePoint C hI) _ (hInv gamma Z hZ),
      projection_val_of_mem Gamma C (basePoint C hI) Z hZ, OrbitSurface.projection_smul]
  · have hNot : gamma • Z ∉ C := fun h =>
      hZ (by simpa only [inv_smul_smul] using hInv gamma⁻¹ (gamma • Z) h)
    simp only [projection, dite_eq_right hZ, dite_eq_right hNot]

theorem actual_domain_framed_interior_eq (Gamma : Subgroup SL(2, ℝ))
    (C : Set ℍ) (hInv : Invariant Gamma C) (gamma : Gamma) :
    framedOpenSet (gamma : SL(2, ℝ))⁻¹ (planeInterior C) = planeInterior C := by
  ext p
  constructor
  · rintro ⟨hupper, hp⟩
    change moebiusPlane ((gamma : SL(2, ℝ))⁻¹)⁻¹ p ∈ planeInterior C at hp
    rw [inv_inv] at hp
    have hi := actual_plane_interior_deck_maps Gamma C hInv gamma⁻¹ hp
    simpa only [Subgroup.coe_inv, moebiusPlane_inv _ p hupper] using hi
  · intro hp
    refine ⟨hp.1, ?_⟩
    change moebiusPlane ((gamma : SL(2, ℝ))⁻¹)⁻¹ p ∈ planeInterior C
    rw [inv_inv]
    exact actual_plane_interior_deck_maps Gamma C hInv gamma hp

theorem actual_domain_weak_deck_covariance (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (C : Set ℍ) (hInv : Invariant Gamma C) (hI : (interior C).Nonempty)
    (u : Space Gamma C → ℂ) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Gamma C hI u) gx gy)
    (gamma : Gamma) :
    WeakGradientOn (planeInterior C) (domainPlaneLift Gamma C hI u)
      (moebiusWeakGradientX (gamma : SL(2, ℝ))⁻¹ gx gy)
      (moebiusWeakGradientY (gamma : SL(2, ℝ))⁻¹ gx gy) := by
  have h := actual_moebius_weakGradient_transport (gamma : SL(2, ℝ))⁻¹
    (planeInterior_isOpen C) (fun _ hp => hp.1) (domainPlaneLift Gamma C hI u) gx gy hw
  rw [actual_domain_framed_interior_eq Gamma C hInv gamma] at h
  simp only [inv_inv] at h
  exact weakGradientOn_congr_function (planeInterior_isOpen C).measurableSet
    (fun p hp => actual_domain_lift_deck_invariant Gamma C hInv hI u gamma hp.1) h

theorem actual_domain_weak_density_deck_invariant (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (C : Set ℍ) (hInv : Invariant Gamma C) (hI : (interior C).Nonempty)
    (hgeo : LocallyGeodesicBoundary C) (u : Space Gamma C → ℂ) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Gamma C hI u) gx gy)
    (gamma : Gamma) :
    ∀ᵐ z : ℍ ∂volume,
      C.indicator (fun y : ℍ => ENNReal.ofReal (y.im ^ 2 *
        (‖gx (y.re, y.im)‖ ^ 2 + ‖gy (y.re, y.im)‖ ^ 2))) (gamma • z) =
      C.indicator (fun y : ℍ => ENNReal.ofReal (y.im ^ 2 *
        (‖gx (y.re, y.im)‖ ^ 2 + ‖gy (y.re, y.im)‖ ^ 2))) z := by
  have hweak := actual_domain_weak_deck_covariance Gamma C hInv hI u gx gy hw gamma
  have he := actual_domain_weak_gradient_unique_upstairs Gamma C hI hgeo hweak hw
  filter_upwards [he] with z hz
  by_cases hzC : z ∈ C
  · rw [indicator_of_mem (hInv gamma z hzC), indicator_of_mem hzC]
    have h := actual_moebius_weak_density (gamma : SL(2, ℝ))⁻¹ gx gy (gamma • z)
    simp only [Subgroup.smul_def, inv_smul_smul] at h
    rw [(hz hzC).1, (hz hzC).2] at h
    exact congrArg ENNReal.ofReal h.symm
  · have hn : gamma • z ∉ C := by
      intro hm
      have hi := hInv gamma⁻¹ (gamma • z) hm
      exact hzC (by simpa only [inv_smul_smul] using hi)
    rw [indicator_of_notMem hn, indicator_of_notMem hzC]

end WP.V5.Stage1.FermiCollar
