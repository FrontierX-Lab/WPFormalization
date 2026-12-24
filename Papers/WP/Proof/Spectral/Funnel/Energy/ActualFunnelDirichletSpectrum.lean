import Papers.WP.Proof.Spectral.Funnel.Energy.ActualFunnelWeakDirichlet
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspDirichletSpectrum
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The genuine homogeneous Dirichlet spectrum of the same exterior
whose weak form occurs in the funnel mode argument. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.FunnelModes

open Set Metric MeasureTheory
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.DenseCuspZero WP.V5.Spectral.OperatorFormCore
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates ConvexDomain
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Nonempty interiors supply a nonzero vector in the actual restricted
L² even when the whole exterior has infinite area. -/
private theorem exteriorL2_nontrivial (M : Set (OrbitSurface Γ))
    (hM : (interior M).Nonempty) : Nontrivial (CoreL2 M) := by
  obtain ⟨x,hx⟩ := hM
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let B := Metric.ball x r
  let μ := (OrbitSurface.area Γ).restrict (interior M)
  have hMeasure : μ B = OrbitSurface.area Γ B := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_eq_left.mpr hB]
  have hPos : 0 < μ B := by
    rw [hMeasure]
    exact Metric.isOpen_ball.measure_pos _ ⟨x,Metric.mem_ball_self hr⟩
  have hFin : μ B ≠ ⊤ := by
    rw [hMeasure]
    exact measure_ball_lt_top.ne
  let f : CoreL2 M := indicatorConstLp 2 Metric.isOpen_ball.measurableSet hFin (1 : ℂ)
  have hNorm := norm_indicatorConstLp (μ := μ) (p := 2) (hs := Metric.isOpen_ball.measurableSet)
    (hμs := hFin) (c := (1:ℂ)) (by norm_num) (by norm_num)
  have hReal : 0 < μ.real B := ENNReal.toReal_pos hPos.ne' hFin
  have hf : 0 < ‖f‖ := by
    change 0 < ‖indicatorConstLp 2 Metric.isOpen_ball.measurableSet hFin (1:ℂ)‖
    rw [hNorm]
    exact mul_pos (by simp) (Real.rpow_pos_of_pos hReal _)
  exact nontrivial_of_ne f 0 (norm_ne_zero_iff.mp hf.ne')

private theorem dirichlet_spectrum_minimum_ge_quarter (M : Set (ActualPDE.Surface Γ))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    [Nontrivial (CoreL2 M)] (hQuarter : (1/4 : ℝ≥0∞) ≤ coreDirichletBottom M) :
    ∃ b : ℝ, 1/4 ≤ b ∧ IsLeast (PartialSpectral.realSpectrum (originalCoreDirichletLaplacian M hG)) b := by
  let b : ℝ := ‖inclusionResolvent (D := closedCoreFormGraph M) (H := CoreL2 M) (coreFormProjection M)‖⁻¹ - 1
  have hb : IsLeast (PartialSpectral.realSpectrum (originalCoreDirichletLaplacian M hG)) b := by
    unfold originalCoreDirichletLaplacian
    apply inclusionOperator_isLeast_realSpectrum
  have hQ : (1/4 : ℝ≥0∞) ≤ ENNReal.ofReal b := by
    rwa [originalCoreDirichletLaplacian_bottom M hG, hb.csInf_eq] at hQuarter
  have hPositive : 0 < ENNReal.ofReal b := (by norm_num : 0 < (1/4 : ℝ≥0∞)).trans_le hQ
  have hLower := ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ
  rw [ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (ENNReal.ofReal_pos.mp hPositive).le] at hLower
  exact ⟨b,hLower,hb⟩

section Exterior

variable (C : Set ℍ) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
  (hgeo : LocallyGeodesicBoundary C) (hInv : Invariant Γ C)
  (o : ℍ) (ho : o ∈ interior C) (γ : Γ)
  (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
  (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
  (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0)
  (hBoundary : OrbitSurface.projection Γ '' range (conjugateAxis (conjugator γ hγ)) =
    OrbitSurface.projection Γ '' frontier C)
  (hinj : InjOn (OrbitSurface.projection Γ)
    ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0:ℝ) ×ˢ Ico (0:ℝ) 1)))

include hc hconv hInv ho in
/-- The actual outward side has nonempty interior. Its positive Fermi
coordinate separates it from every point of the projected core. -/
private theorem outwardInterior_nonempty (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
    (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0) :
    (interior (imageDomain Γ C)ᶜ).Nonempty := by
  rw [(imageDomain_closed Γ C hInv hc).isOpen_compl.interior_eq]
  let E := axialFermiChart (γ : SL(2, ℝ)) hγ
  let z := E.symm (1,0)
  have hz : (E z).1 = 1 := congrArg Prod.fst (E.apply_symm_apply (1,0))
  refine ⟨OrbitSurface.projection Γ z,?_⟩
  rintro ⟨y,hy,he⟩
  have hDist := exterior_fermi_radial_le_quotient_distance_to_core Γ C hconv hInv o ho γ hγ hAxis hSide
    z y (show 0 < (E z).1 by rw [hz]; norm_num) hy
  rw [show (axialFermiChart (γ : SL(2, ℝ)) hγ z).1 = 1 from hz, he, dist_self] at hDist
  norm_num at hDist

include hc hconv hgeo hInv ho hAxis hSide hBoundary hinj

/-- The real spectrum of the original zero-extension Dirichlet operator
on the same geometric funnel has a minimum at or above one quarter. -/
theorem actual_funnel_dirichlet_spectrum_lower :
    let M := (imageDomain Γ C)ᶜ
    ∃ (hInjective : Function.Injective (coreFormProjection M))
      (hDense : DenseRange (coreFormProjection M)),
      let A := originalCoreDirichletLaplacianAtProjection M hInjective hDense
      ∃ b : ℝ, 1/4 ≤ b ∧ IsLeast (PartialSpectral.realSpectrum A) b := by
  dsimp only
  let M := (imageDomain Γ C)ᶜ
  have hM : (interior M).Nonempty := outwardInterior_nonempty Γ C hc hconv hInv o ho γ hγ hAxis hSide
  let : Nontrivial (CoreL2 M) := exteriorL2_nontrivial Γ M hM
  let hG := ActualOperator.closedDifferentialGraph_singleValued Γ
  refine ⟨coreFormProjection_injective M hG, coreFormProjection_dense M hG, ?_⟩
  rw [originalCoreDirichletLaplacianAtProjection_eq M hG]
  exact dirichlet_spectrum_minimum_ge_quarter Γ M hG
    (actual_funnel_coreDirichletBottom_lower Γ C hc hconv hgeo hInv o ho γ hγ hAxis hSide hBoundary hinj)

end Exterior

end WP.V5.Spectral.FunnelModes
