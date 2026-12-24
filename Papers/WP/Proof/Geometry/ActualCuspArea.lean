import Papers.WP.Proof.Geometry.HoroballPeriodStrip
import Papers.WP.Proof.Geometry.HyperbolicMeasure

noncomputable section
open scoped MatrixGroups UpperHalfPlane ENNReal Pointwise
open Set Topology MeasureTheory

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis
open HyperbolicModel.Axial.AxisClassification

theorem measurableSet_cuspPeriodStrip (P : SL(2, ℝ)) (q e : ℝ) :
    MeasurableSet (cuspPeriodStrip P q e) :=
  (Homeomorph.smul P : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr
    (measurableSet_horoballStrip _ _)

/-- Actual area of the framed period strip for the original displacement
threshold. The shift length cancels; both trace signs and q signs are retained. -/
theorem volume_cuspPeriodStrip (P : SL(2, ℝ)) (q e : ℝ) (hq : q ≠ 0) (he : 0 < e) :
    volume (cuspPeriodStrip P q e) = ENNReal.ofReal (2 * Real.sinh e) := by
  change volume ((Matrix.SpecialLinearGroup.mapGL ℝ P) •
    horoballStrip |q| (|q| / (2 * Real.sinh e))) = _
  rw [measure_smul, volume_horoballStrip _ _
    (div_pos (abs_pos.mpr hq) (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he)))]
  congr 1
  field_simp [abs_ne_zero.mpr hq]

/-- Exact area of the open cusp image in the same original orbit surface,
computed by the actual injective half-open period strip upstairs. -/
theorem area_projected_parabolic_horoball (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2)
    (hprim : ∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ γ)
    (e : ℝ) (he : 0 < e) (hesmall : e ≤ 1 / 4) :
    OrbitSurface.area Γ (OrbitSurface.projection Γ '' displacementRegion γ e) =
      ENNReal.ofReal (2 * Real.sinh e) := by
  obtain ⟨P,q,hform⟩ := exists_signed_unipotent_frame γ ht
  let Γ' := HyperbolicCollar.conjugatedGroup Γ P
  let : IsCancelSMul Γ' ℍ := HyperbolicCollar.conjugatedGroup_free Γ P
  let E : Γ ≃* Γ' := toFrameEquiv Γ P
  have hne : E γ ≠ 1 := by
    intro hh
    exact hγne (E.injective (by simpa using hh))
  have hq : q ≠ 0 := signed_parameter_ne_zero Γ' (E γ) q hne hform
  rw [← projection_image_cuspPeriodStrip Γ γ P q e hq he hform]
  rw [OrbitSurface.area_image Γ (measurableSet_cuspPeriodStrip P q e)
    (projection_injOn_cuspPeriodStrip Γ γ hγne ht hprim P q e hq he hesmall hform)]
  exact volume_cuspPeriodStrip P q e hq he

theorem area_cuspInclusion_image (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2)
    (hprim : ∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ γ)
    (e : ℝ) (he : 0 < e) (hesmall : e ≤ 1 / 4) :
    OrbitSurface.area Γ (cuspInclusion Γ γ '' cyclicCusp γ e) =
      ENNReal.ofReal (2 * Real.sinh e) := by
  rw [cuspInclusion_image]
  exact area_projected_parabolic_horoball Γ γ hγne ht hprim e he hesmall

theorem projected_parabolic_horoball_area_pos (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2)
    (hprim : ∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ γ)
    (e : ℝ) (he : 0 < e) (hesmall : e ≤ 1 / 4) :
    0 < OrbitSurface.area Γ (OrbitSurface.projection Γ '' displacementRegion γ e) := by
  rw [area_projected_parabolic_horoball Γ γ hγne ht hprim e he hesmall]
  exact ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he))

theorem projected_parabolic_horoball_area_finite (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2)
    (hprim : ∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ γ)
    (e : ℝ) (he : 0 < e) (hesmall : e ≤ 1 / 4) :
    OrbitSurface.area Γ (OrbitSurface.projection Γ '' displacementRegion γ e) ≠ ⊤ := by
  rw [area_projected_parabolic_horoball Γ γ hγne ht hprim e he hesmall]
  exact ENNReal.ofReal_ne_top

end WP.Geometry.HyperbolicCusps
