import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicModelResolvent
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalGreenSpatialReadout
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalEffectiveDeck

/-! The holomorphic cyclic model inverse starts at the genuine
deck-periodized spatial Green kernel on the real initial line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped MatrixGroups UpperHalfPlane InnerProductSpace

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.ActualOperator
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Spectral.ModelZeta

/-- The negative true cyclic inverse uses the same original complete
cyclic group in its spatial Green matrix coefficient. -/
theorem actual_cyclic_model_resolvent_inner_dirichlet
    (H : Subgroup SL(2, ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    (g : SL(2, ℝ)) (hH : H = Subgroup.zpowers g)
    (hG : GraphSingleValued (closedDifferentialGraph H)) (r : ℝ) (hr : 1 < r)
    (u v : ActualPDE.Surface H → ℂ) (hu : Continuous u) (hv : Continuous v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    (hU : MemLp u 2 (ActualPDE.surfaceArea H)) (hV : MemLp v 2 (ActualPDE.surfaceArea H))
    (M : ℝ) (hM : ∀ x, ‖u x‖ ≤ M) :
    inner ℂ (hV.toLp v) (partialResolvent (laplacian H hG) ((r : ℂ)*(1-(r : ℂ))) (hU.toLp u)) =
      ∫ q, inner ℂ (v q) (∫ y in dirichletCell H UpperHalfPlane.I,
        orbitHyperbolicGreenKernel H (r : ℂ) q (OrbitSurface.projection H y) *
          u (OrbitSurface.projection H y)) ∂ActualPDE.surfaceArea H := by
  obtain ⟨Γ,l,hl,_⟩ := WP.Spectral.RelativeGeodesic.exists_surface_group_with_original_free_matrix_deck H
  cases hl
  let A := laplacian l.group hG
  let β := (r : ℂ)*(1-(r : ℂ))
  let R := partialResolvent A β
  have hr' : (r : ℂ) ∈ rightHalfPlane (1/2) := by
    change (1/2 : ℝ) < (r : ℂ).re
    rw [Complex.ofReal_re]
    linarith only [hr]
  have hRes : IsResolventAt A β := actual_cyclic_model_isResolventAt l.group g hH hG _ hr'
  have hβ : β = -((r : ℂ)*((r : ℂ)-1)) := by dsimp only [β]; ring
  have hRight (f : ActualPDE.L2Space l.group) : ∃ h : R f ∈ A.domain,
      A ⟨R f,h⟩ + ((r : ℂ)*((r : ℂ)-1)) • R f = f := by
    obtain ⟨h,hEq⟩ := partialResolvent_right A β hRes f
    change A ⟨R f,h⟩ - β • R f = f at hEq
    exact ⟨h,by simpa only [hβ,neg_smul,sub_neg_eq_add] using hEq⟩
  have hLeft (f : A.domain) :
      R (A f + ((r : ℂ)*((r : ℂ)-1)) • (f : ActualPDE.L2Space l.group)) = (f : ActualPDE.L2Space l.group) := by
    have hEq := partialResolvent_left A β hRes f
    change R (A f - β • (f : ActualPDE.L2Space l.group)) = (f : ActualPDE.L2Space l.group) at hEq
    simpa only [hβ,neg_smul,sub_neg_eq_add] using hEq
  exact actual_closed_resolvent_inner_dirichlet Γ l r hr hG R hRight hLeft
    u v hu hv hcu hcv hU hV M hM

end WP.V5.Spectral.SchulzeExact
