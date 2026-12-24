import Papers.WP.Proof.Spectral.Hecke.Group.CoreInversion
import Papers.WP.Proof.Spectral.Hecke.Group.CoreFunnelExteriors

/-! Logarithmic radius for the actual twice-trimmed two-parabolic core. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.HeckeIndexTwoProof

open Set UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.BasedCarrier
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.NativeCorePI1Proof WP.V5.Stage1.FunnelSmoothFamily
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups

/-- In the same actual physical quotient, trimming the first and second
depth-four cusps leaves core points with a genuine logarithmically bounded
lift. The estimate covers the full retained core and its finite boundary. -/
theorem actual_trimmed_core_lift_log_distance (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) (x : Fin 1→ℝ) (hx : ∀ i,0<x i)
    (rho : MarkedRepresentation P (carrierBoundaryLengths 2 x))
    (hw : 3≤2*Real.cosh (x 0/4)) :
    let w := 2*Real.cosh (x 0/4)
    let Γ := twoParabolicSLGroup w
    let Λ := sourceParabolicAtWaist (x 0) (hx 0)
    let S := imageDomain Γ (CoreCover.coreDomain Λ.val.group)
    let C := projectedDepthFourCusp w (firstCuspFrame w)∪projectedDepthFourCusp w (secondCuspFrame w)
    ∀ p∈S\C, ∃ z : ℍ, OrbitSurface.projection Γ z=p ∧
      dist z UpperHalfPlane.I≤Real.log 36+2*Real.log w := by
  dsimp only
  let s : Waist := ⟨x 0,hx 0⟩
  let w := 2*Real.cosh (s.val/4)
  let Γ := twoParabolicSLGroup w
  let Λ := sourceParabolicAtWaist s.val s.property
  let C := CoreCover.coreDomain Λ.val.group
  have hw' : 2<w := source_waist_parameter_gt_two s.val s.property
  have hw₀ : 0<w := by linarith
  intro p hp
  obtain ⟨z,hz,hp'⟩ := projection_closedHeckeStrip_two_copies w hw' p
  have hLift (v : ℍ) (hv : OrbitSurface.projection Γ v=p) : v∈C := by
    rw [←preimage_imageDomain Γ C (lift_core_invariant Λ (literalWaistLift s))]
    change OrbitSurface.projection Γ v∈imageDomain Γ C
    rw [hv]
    exact hp.1
  have hW (hzC : z∈C) (hy : z.im≤4*w) :
      dist z UpperHalfPlane.I≤Real.log 36+2*Real.log w := by
    have hh := actual_core_exterior_funnel_circles R P pants x hx rho z hzC
    exact hecke_truncated_polygon_dist_I w hw z hz.1 hz.2 hh.1 hh.2 hy
  rcases hp' with he|he
  · refine ⟨z,he,hW (hLift z he) (le_of_not_gt ?_)⟩
    intro hy
    exact hp.2 (Or.inl (he ▸ projection_mem_first_depth_four_cusp w hw₀ z hy))
  · refine ⟨heckeInversion • z,he,?_⟩
    have hCore : z∈C := (actual_core_inversion_mem_iff s z).mp (hLift _ he)
    have hy : z.im≤4*w := le_of_not_gt (fun hy =>
      hp.2 (Or.inr (he ▸ projection_mem_second_depth_four_cusp w hw₀ z hy)))
    have hd : dist (heckeInversion • z) UpperHalfPlane.I=dist z UpperHalfPlane.I := by
      simpa only [inversion_fixes_I] using (isometry_smul ℍ heckeInversion).dist_eq z UpperHalfPlane.I
    rw [hd]
    exact hW hCore hy

end WP.V5.Spectral.HeckeIndexTwoProof
