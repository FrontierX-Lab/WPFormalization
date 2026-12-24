import Papers.WP.Proof.Spectral.Cusps.CuspBandLinear
import Papers.WP.Proof.Spectral.Cusps.ActualSpectralSplit

/-! One band per cusp detects exactly the residual directions at fixed energy.
The band is independent of the selected energy and of the cusp tail heights. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Task2.CriticalMoving.Cusps

open Set Filter MeasureTheory InnerProductSpace PartialSpectral ActualOperator
open WP.Geometry.HyperbolicModel WP.V5.Stage1.EisensteinResidualClassical
open scoped MatrixGroups UpperHalfPlane ENNReal _root_.Topology InnerProductSpace

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : CuspAtlas Γ) (hG : GraphSingleValued (closedDifferentialGraph Γ))
local notation "A" => laplacian Γ hG
local notation "V" => ActualOperator.H Γ
local notation "μ" => ActualPDE.surfaceArea Γ

private theorem band_power_ne_zero (σ : ℝ) :
    (∫ y in Icc (1 : ℝ) 2, (y : ℂ) ^ (1 - (σ : ℂ))) ≠ 0 := by
  have he : (∫ y in Icc (1 : ℝ) 2, (y : ℂ) ^ (1 - (σ : ℂ))) =
      ((∫ y in Icc (1 : ℝ) 2, y ^ (1 - σ) : ℝ) : ℂ) := by
    trans ∫ y in Icc (1 : ℝ) 2, ((y ^ (1 - σ) : ℝ) : ℂ)
    swap
    · exact integral_ofReal
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
      (Complex.ofReal_cpow (zero_le_one.trans hy.1) (1 - σ)).symm
  rw [he, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  apply Complex.ofReal_ne_zero.mpr
  apply ne_of_gt
  refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ⟨1, by norm_num, by simp⟩
  · intro y hy
    exact (Real.continuousAt_rpow_const _ _
      (Or.inl (zero_lt_one.trans_le hy.1).ne')).continuousWithinAt
  · exact fun y hy => Real.rpow_nonneg (zero_lt_one.trans hy.1).le _

/-- All cuspidal classes annihilate these bounded band readouts. -/
theorem cuspBand_zero_of_cuspidal (u : V) (hu : u ∈ cuspidalSubspace C)
    (j : Fin C.count) : cuspBand C j u = 0 := by
  have h := Lp.memLp u
  have he := (actual_cuspidalSubspace_mem_iff_zeroConstantTerms C h).mp
    (by rwa [Lp.toLp_coeFn])
  have ht := cuspBand_literal C j h
  rw [Lp.toLp_coeFn] at ht
  rw [ht]
  have hm : (volume : Measure ℝ).restrict (Icc 1 2) ≤ heightMeasure :=
    Measure.restrict_mono_set _ fun _ hy => zero_lt_one.trans_le hy.1
  exact (integral_congr_ae (show (fun y => ∫ x in Icc (0 : ℝ) 1, pullback C u j x y)
    =ᵐ[volume.restrict (Icc (1 : ℝ) 2)] fun _ => 0 from
    (he.2 j).filter_mono (ae_mono hm))).trans (integral_zero _ _)

/-- A subquarter eigenvector with zero band readings is genuinely cuspidal. -/
theorem cuspidal_of_cuspBand_zero (v : ℝ) (hv : v ∈ Ico (0 : ℝ) (1 / 4)) (u : V)
    (hu : u ∈ eigenspace A v) (h : ∀ j, cuspBand C j u = 0) :
    u ∈ cuspidalSubspace C := by
  let σ := 1 / 2 + Real.sqrt (1 / 4 - v)
  have hs : 0 < Real.sqrt (1 / 4 - v) := Real.sqrt_pos.mpr (sub_pos.mpr hv.2)
  have hσ : 1 / 2 < (σ : ℂ).re := by rw [Complex.ofReal_re]; dsimp [σ]; linarith
  have hvσ : σ * (1 - σ) = v := by
    dsimp [σ]
    nlinarith only [Real.sq_sqrt (sub_nonneg.mpr hv.2.le)]
  rw [← SetLike.mem_coe, ActualOperator.eigenspace_carrier_eq_pde Γ hG] at hu
  obtain ⟨f, hf, hEq⟩ := hu
  have hPDE (z : ℍ) : ActualPDE.positiveHyperbolicExpression Γ f z =
      (σ : ℂ) * (1 - (σ : ℂ)) * f (OrbitSurface.projection Γ z) := by
    simpa only [← hvσ, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one] using hf.2 z
  rw [← hEq, actual_cuspidalSubspace_mem_iff_zeroConstantTerms C hf.1.2]
  refine ⟨actual_cusp_hasRegularPullback C hf.1.2, fun j => ?_⟩
  obtain ⟨b, hb⟩ := actual_l2_outgoing_physical_constant_mode Γ C f j (σ : ℂ) hσ
    hf.1.1 hPDE hf.1.2
  have he (y : ℝ) (hy : 0 < y) :
      (∫ x, pullback C f j x y ∂horocycleMeasure) = b * (y : ℂ) ^ (1 - (σ : ℂ)) := by
    simp only [pullback, horocycleMeasure, dite_eq_left hy]
    exact hb ⟨y, hy⟩
  have hz : b * (∫ y in Icc (1 : ℝ) 2, (y : ℂ) ^ (1 - (σ : ℂ))) = 0 := by
    rw [← integral_const_mul, ← h j, ← hEq, cuspBand_literal C j hf.1.2]
    exact setIntegral_congr_fun measurableSet_Icc fun y hy =>
      (he y (zero_lt_one.trans_le hy.1)).symm
  have hb₀ := (mul_eq_zero.mp hz).resolve_right (band_power_ne_zero σ)
  have hp : ∀ᵐ y ∂heightMeasure, 0 < y := ae_restrict_mem measurableSet_Ioi
  filter_upwards [hp] with y hy
  rw [he y hy, hb₀, zero_mul]


/-- The actual residual directions, including those for a mixed eigenvalue,
are precisely the projections of the Riesz vectors of these fixed band readings. -/
theorem residualEigenspace_eq_cuspBand_span [IsFiniteMeasure μ] (e : LowEnergy) :
    let E := eigenspace A e.val
    let _ : FiniteDimensional ℂ E := finite_area_eigenspaces Γ hG e.val
    let _ : CompleteSpace E := FiniteDimensional.complete ℂ E
    residualEigenspace C hG e.val = Submodule.span ℂ
      (range fun j => E.starProjection ((toDual ℂ V).symm (cuspBand C j))) := by
  let E := eigenspace A e.val
  let _ : FiniteDimensional ℂ E := finite_area_eigenspaces Γ hG e.val
  let _ : CompleteSpace E := FiniteDimensional.complete ℂ E
  let B := fun j => E.starProjection ((toDual ℂ V).symm (cuspBand C j))
  have hB (j : Fin C.count) (u : V) (hu : u ∈ E) :
      ⟪B j, u⟫_ℂ = cuspBand C j u := by
    have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_starProjection E)
    have he : ⟪B j, u⟫_ℂ = ⟪(toDual ℂ V).symm (cuspBand C j), E.starProjection u⟫_ℂ := hs _ _
    rw [he, E.starProjection_eq_self_iff.mpr hu, toDual_symm_apply]
  have hr : residualEigenspace C hG e.val = E ⊓ (cuspidalSubspace C)ᗮ := ite_eq_left e.property
  have hs := actual_low_eigenspace_split C hG e.val e.property
  rw [hr] at hs
  change residualEigenspace C hG e.val = Submodule.span ℂ (range B)
  rw [hr]
  apply eq_span_range_of_orthogonal_detector
  · intro j
    have hm : B j ∈ E := E.starProjection_apply_mem _
    obtain ⟨u, hu, w, hw, h⟩ := Submodule.mem_sup.mp
      (show B j ∈ cuspidalEigenspace C hG e.val ⊔ E ⊓ (cuspidalSubspace C)ᗮ by rwa [← hs])
    have hwu : ⟪w, u⟫_ℂ = 0 := inner_eq_zero_symm.mp (hw.2 u hu.2)
    have huB := (hB j u hu.1).trans (cuspBand_zero_of_cuspidal C u hu.2 j)
    rw [← h, inner_add_left, hwu, add_zero, inner_self_eq_zero] at huB
    rwa [← h, huB, zero_add]
  · intro u hu ho
    apply cuspidal_of_cuspBand_zero C hG e.val e.property u hu
    exact fun j => (hB j u hu).symm.trans (ho j)

end WP.V5.Task2.CriticalMoving.Cusps
