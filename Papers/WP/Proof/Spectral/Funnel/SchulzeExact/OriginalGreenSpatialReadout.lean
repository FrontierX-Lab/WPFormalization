import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalGreenClosedResolvent
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalGreenPlaneRow

/-! The original closed hyperbolic resolvent's exact spatial Green kernel. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups InnerProductSpace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving WP.V5.AmbientSpectral
open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Spectral.SchulzeExact

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => ActualPDE.Surface l.group
local notation "H" => ActualPDE.L2Space l.group
local notation "qArea" => ActualPDE.surfaceArea l.group
local notation "π" => OrbitSurface.projection l.group

/-- The same operator that inverts the actual closed Laplacian has the
literal deck-periodized Green kernel in physical compact-test pairings. -/
theorem original_green_spherical_operator_inner_dirichlet (s : ℝ) (hs : 1 < s)
    (u v : Q → ℂ) (hu : Continuous u) (hv : Continuous v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    (hU : MemLp u 2 qArea) (hV : MemLp v 2 qArea)
    (M : ℝ) (hM : ∀ q, ‖u q‖ ≤ M) :
    inner ℂ (hV.toLp v) (originalGreenSphericalOperator Γ l s hs (hU.toLp u)) =
      ∫ q, inner ℂ (v q) (∫ y in dirichletCell l.group UpperHalfPlane.I,
        orbitHyperbolicGreenKernel l.group (s : ℂ) q (π y) * u (π y)) ∂qArea := by
  rw [original_green_spherical_operator_inner Γ l s hs u v hu hv hcu hcv hU hV M hM]
  apply integral_congr_ae
  apply ae_of_all
  intro q
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective l.group q
  have hRow := (original_green_dirichlet_eq_angular Γ l s hs u hu M hM z).symm
  simpa only [actualPolarDensity,freeHyperbolicGreenWeight,smul_eq_mul] using
    congrArg (fun w : ℂ => inner ℂ (v (π z)) w) hRow

/-- Any literal two-sided original negative resolvent has the same
measured spatial matrix coefficients. -/
theorem actual_closed_resolvent_inner_dirichlet (s : ℝ) (hs : 1 < s)
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (R : H →L[ℂ] H)
    (hRight : ∀ f : H, ∃ h : R f ∈ (ActualOperator.laplacian l.group hG).domain,
      ActualOperator.laplacian l.group hG ⟨R f,h⟩ + ((s : ℂ) * ((s : ℂ) - 1)) • R f = f)
    (hLeft : ∀ u : (ActualOperator.laplacian l.group hG).domain,
      R (ActualOperator.laplacian l.group hG u +
        ((s : ℂ) * ((s : ℂ) - 1)) • (u : H)) = (u : H))
    (u v : Q → ℂ) (hu : Continuous u) (hv : Continuous v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    (hU : MemLp u 2 qArea) (hV : MemLp v 2 qArea)
    (M : ℝ) (hM : ∀ q, ‖u q‖ ≤ M) :
    inner ℂ (hV.toLp v) (R (hU.toLp u)) =
      ∫ q, inner ℂ (v q) (∫ y in dirichletCell l.group UpperHalfPlane.I,
        orbitHyperbolicGreenKernel l.group (s : ℂ) q (π y) * u (π y)) ∂qArea := by
  rw [← original_green_spherical_operator_eq_resolvent Γ l s hs hG R hRight hLeft]
  exact original_green_spherical_operator_inner_dirichlet Γ l s hs
    u v hu hv hcu hcv hU hV M hM

end WP.V5.Spectral.SchulzeExact
