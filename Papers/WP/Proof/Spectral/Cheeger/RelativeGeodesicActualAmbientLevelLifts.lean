import Papers.WP.Proof.Geometry.HyperbolicSmooth
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothLevels
import Papers.WP.Proof.Geometry.ActualCuspAmbientCoordinates

/-! The actual orbit-covering scalar lifts for the regular level problem. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff UpperHalfPlane MatrixGroups Manifold

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original smooth upstairs scalar, read in a genuine orbit covering sheet. -/
def originalAmbientLevelLift (f : ℂ → ℝ) (a : ℍ) (q : OrbitSurface Γ) : ℝ :=
  f (OrbitSurface.localInverse Γ a q : ℍ)

/-- The local scalar extensions are smooth on the original ambient surface. -/
theorem originalAmbientLevelLift_contMDiffOn (f : ℂ → ℝ)
    (hf : ContDiffOn ℝ ∞ f ActualPDE.upperHalfPlaneSet) (a : ℍ) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (originalAmbientLevelLift Γ f a)
      (OrbitSurface.localInverse Γ a).source := by
  intro q hq
  let l := OrbitSurface.localInverse Γ a
  have hLoc := (real_contMDiffAt_of_complex (OrbitSurface.analyticAt_localInverse Γ a hq)).of_le
     (show (∞ : ℕ∞ω) ≤ ω from le_top)
  have hCoe := (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiff_coe (l q))).of_le
     (show (∞ : ℕ∞ω) ≤ ω from le_top)
  have hOpen : IsOpen ActualPDE.upperHalfPlaneSet :=
    isOpen_lt continuous_const Complex.continuous_im
  have hF := (hf.contDiffAt (hOpen.mem_nhds (l q).im_pos)).contMDiffAt
  exact (hF.comp q (hCoe.comp q hLoc)).contMDiffWithinAt

/-- On the actual closed carrier, every sheet reads the same given scalar. -/
theorem originalAmbientLevelLift_eq_on_piece (C : Set ℍ) (hC : Invariant Γ C)
    (u : Space Γ C → ℝ) (f : ℂ → ℝ)
    (hread : ∀ x : C, f (x.val : ℂ) = u (restrictedProjection Γ C x))
    (a : ℍ) (q : Space Γ C) (hq : q.val ∈ (OrbitSurface.localInverse Γ a).source) :
    originalAmbientLevelLift Γ f a q.val = u q := by
  let l := OrbitSurface.localInverse Γ a
  let w := l q.val
  have hw : OrbitSurface.projection Γ w = q.val := by
    simpa only [w, l, OrbitSurface.localInverse_symm] using l.left_inv hq
  have hwC : w ∈ C := by
    rw [← preimage_imageDomain Γ C hC]
    change OrbitSurface.projection Γ w ∈ imageDomain Γ C
    rw [hw]
    exact q.property
  refine (hread ⟨w, hwC⟩).trans ?_
  exact congrArg u (Subtype.ext hw)

/-- Every original ambient point has a supporting chart from this same family. -/
theorem originalAmbientLevelLift_cover (q : OrbitSurface Γ) :
    ∃ a : ℍ, q ∈ (OrbitSurface.localInverse Γ a).source := by
  obtain ⟨a, ha⟩ := OrbitSurface.projection_surjective Γ q
  refine ⟨a, ?_⟩
  let l := OrbitSurface.localInverse Γ a
  have haT : a ∈ l.target :=
    (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.self_mem_localInverseAt_target
  have hp := l.map_target haT
  simpa only [l, OrbitSurface.localInverse_symm, ha] using hp

end WP.Spectral.RelativeGeodesic
