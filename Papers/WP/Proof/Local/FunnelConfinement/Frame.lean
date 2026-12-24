import Papers.WP.Proof.Local.FunnelConfinement.Displacement
import Papers.WP.Proof.Local.FixedTuple.Definitions

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane Classical Pointwise
namespace WP.V5.Local.FunnelConfinement
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FixedTuple

/-- The ORIGINAL frame-read displacement window is exactly the actual
Poincare displacement at that frame's basepoint, with no scale change. -/
theorem displacement_frame_basepoint (h g : PSL2) :
    dist (h • UpperHalfPlane.I) (g • (h • UpperHalfPlane.I))=displacement (h⁻¹*g*h) := by
  have he := (isometry_smul UpperHalfPlane h).dist_eq UpperHalfPlane.I ((h⁻¹*g*h) • UpperHalfPlane.I)
  simpa only [displacement,←smul_eq_act,mul_smul,smul_inv_smul] using he

/-- The exact original primitive-tuple/window/frame instantiation of the
R/2 metric confinement bridge. Full-support-to-mover is still a separate
own geometric obligation, never an added source field. -/
theorem actual_tuple_frame_confinement (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (a : PrimitiveDeckTuple Gamma j) (h : PSL2) (C : Set UpperHalfPlane)
    (hC : ∀ i, (a.val i : PSL2) • C=C)
    (hx : h • UpperHalfPlane.I ∈ Cᶜ) (hWindow : h ∈ windowFrames Gamma R j a)
    (hMover : ∃ i, connectedComponentIn Cᶜ (h • UpperHalfPlane.I)≠
      connectedComponentIn Cᶜ ((a.val i : PSL2) • (h • UpperHalfPlane.I))) :
    infDist (h • UpperHalfPlane.I) C≤R/2 := by
  apply tuple_root_distance_le_half C (fun i => (a.val i : PSL2)) hC (h • UpperHalfPlane.I) hx R _ hMover
  intro i
  rw [displacement_frame_basepoint]
  exact hWindow i

end WP.V5.Local.FunnelConfinement
