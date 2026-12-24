import Papers.WP.Proof.Spectral.EisensteinCompleteness.PhysicalEigenmode
import Papers.WP.Proof.Spectral.EisensteinResidue.PhysicalCuspForcePairing

/-! All outgoing constants of an actual subquarter eigenvector are
detected by its pairings with the original compact cusp forces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Set Filter MeasureTheory InnerProductSpace
open scoped MatrixGroups UpperHalfPlane ENNReal Topology InnerProductSpace ComplexConjugate

namespace WP.V5.Stage1.EisensteinResidualClassical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving PartialSpectral
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open WP.V5.Stage1.RegularizedHeat.EisensteinResidue

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "H" => ActualOperator.H Γ
local notation "μ" => ActualPDE.surfaceArea Γ

theorem actual_cuspidal_of_orthogonal_cusp_forces
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hFub : Cusps.FubiniRepresentativeTarget C)
    (σ : ℝ) (hσ : 1 / 2 < σ) {T : ℝ} (hT : ∀ j, C.height j < T)
    (F : Fin C.count → H)
    (hForce : ∀ j, (F j : Q → ℂ) =ᵐ[μ] explicitActualCuspForce Γ C j (σ : ℂ) T)
    (u : H) (hu : u ∈ eigenspace (ActualOperator.laplacian Γ hG) (σ * (1 - σ)))
    (hOrth : ∀ j, ⟪u, F j⟫_ℂ = 0) : u ∈ Cusps.cuspidalSubspace C := by
  rw [← SetLike.mem_coe, ActualOperator.eigenspace_carrier_eq_pde Γ hG] at hu
  obtain ⟨f, hf, hEq⟩ := hu
  have hAE : f =ᵐ[μ] (u : Q → ℂ) := hEq ▸ hf.1.2.coeFn_toLp.symm
  have hCont : Continuous f := continuous_of_zeroExtendedLift_continuousOn Γ hf.1.1.continuousOn
  have hPDE (z : ℍ) : ActualPDE.positiveHyperbolicExpression Γ f z =
      (σ : ℂ) * (1 - (σ : ℂ)) * f (OrbitSurface.projection Γ z) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one] using hf.2 z
  have hσC : 1 / 2 < (σ : ℂ).re := by simpa only [Complex.ofReal_re] using hσ
  apply Submodule.le_topologicalClosure _ (Submodule.subset_span (s := Cusps.cuspClasses C) ?_)
  refine ⟨f, hf.1.2, hEq, hFub.1 f hf.1.2, fun j => ?_⟩
  obtain ⟨b, hb⟩ := actual_l2_outgoing_physical_constant_mode Γ C f j (σ : ℂ) hσC hf.1.1 hPDE hf.1.2
  have hPair := original_physical_cusp_force_inner Γ C j σ (hT j) u (F j) f hCont hAE
    (hForce j) b (fun y hy => hb ⟨y, (C.height_pos j).trans hy⟩)
  rw [hOrth j] at hPair
  have hn : -(((2 * σ - 1 : ℝ) : ℂ)) ≠ 0 := neg_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr (by linarith only [hσ]))
  have hb₀ : b = 0 := by
    have h := (mul_eq_zero.mp hPair.symm).resolve_left hn
    exact star_eq_zero.mp h
  have hPos : ∀ᵐ y ∂Cusps.heightMeasure, 0 < y := by
    unfold Cusps.heightMeasure
    exact ae_restrict_mem measurableSet_Ioi
  filter_upwards [hPos] with y hy
  simp only [Cusps.pullback, dif_pos hy, Cusps.horocycleMeasure]
  rw [hb ⟨y, hy⟩, hb₀, zero_mul]

end WP.V5.Stage1.EisensteinResidualClassical
