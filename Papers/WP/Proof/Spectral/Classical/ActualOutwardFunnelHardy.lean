import Papers.WP.Proof.Spectral.Funnel.Energy.ActualFunnelDirichletForm
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelExteriorDistance

/-! The actual outward funnel of a primitive convex-core wall has the sharp
energy bound for compact smooth tests on the complete quotient. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.FunnelModes

open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Every compact smooth quotient test, with any waist trace, obeys the sharp
quarter bound in the actual outward period of an oriented primitive wall. -/
theorem actual_outward_wall_hardy
    (C : Set ℍ) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (hInv : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
    (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0)
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hCompact : HasCompactSupport u) (e : ActualPDE.Surface Γ → ℝ)
    (hDensity : ∀ z : ℍ, e (OrbitSurface.projection Γ z) =
      z.im ^ 2 * (‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) 1‖ ^ 2 +
        ‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) Complex.I‖ ^ 2)) :
    let F := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
    let R := OrbitSurface.projection Γ '' (F '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))
    (∫ q in R, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) ≤
      4 * (∫ q in R, e q ∂OrbitSurface.area Γ) := by
  intro F R
  have hU : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet :=
    hu.1.of_le (by simp)
  have hInj := exterior_fermi_periodCell_injective Γ C hc hconv hgeo hInv o ho γ hγ hPrim hAxis hSide
  obtain ⟨b, hb, hBound⟩ := compact_outward_fermi_radial_bounded Γ C hconv hInv o ho γ hγ
    hAxis hSide (tsupport u) hCompact.isCompact
  have hTail : ∃ b : ℝ, ∀ r > b, ∀ t : ℝ, u (OrbitSurface.projection Γ (F (r, t))) = 0 := by
    refine ⟨b, ?_⟩
    intro r hr t
    apply image_eq_zero_of_notMem_tsupport
    intro hMem
    have hw : axialFermiChart (γ : SL(2, ℝ)) hγ (F (r, t)) = (r, t) :=
      (axialFermiChart (γ : SL(2, ℝ)) hγ).apply_symm_apply (r, t)
    have h := hBound (F (r, t)) hMem (by rw [hw]; exact hb.trans_lt hr)
    rw [hw] at h
    exact (not_lt_of_ge h) hr
  have hMain := actual_fermi_outward_smooth_rayleigh_lower Γ γ hγ u hU hInj hTail
  have hEq : complexSurfaceGradientDensity Γ u hU = e := by
    funext q
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
    rw [hDensity z, complexSurfaceGradientDensity_projection]
  change (1 / 4 : ℝ) * (∫ q in R, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) ≤
    (∫ q in R, complexSurfaceGradientDensity Γ u hU q ∂OrbitSurface.area Γ) at hMain
  rw [hEq] at hMain
  linarith only [hMain]

end WP.V5.Spectral.FunnelModes
