import Papers.WP.Proof.Geometry.ActualPhysicalHalfCollarArea.ActualPhysicalHalfCollarArea
import Papers.WP.Proof.Geometry.ActualCuspArea

/-! The area of an actual embedded interior Fermi band bounds the
physical length density on its outer circle by area plus waist length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal Pointwise

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem actual_embedded_half_band_area_le
    (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (r : ℝ) (hr : 0 ≤ r)
    (S : Set (OrbitSurface Γ)) (hFinite : OrbitSurface.area Γ S ≠ ⊤)
    (hEmbed : InjOn (OrbitSurface.projection Γ) (axialClosedHalfCollarCell A hA r))
    (hIn : OrbitSurface.projection Γ '' axialClosedHalfCollarCell A hA r ⊆ S) :
    translationLength A * Real.sinh r ≤ (OrbitSurface.area Γ S).toReal := by
  have hCell : MeasurableSet (axialClosedHalfCollarCell A hA r) :=
    (axialFermiChart A hA).symm.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_Icc.prod measurableSet_Ico)
  have hActual := OrbitSurface.area_image Γ hCell hEmbed
  rw [actual_closed_half_collar_cell_volume A hA r hr] at hActual
  have hMeasure : ENNReal.ofReal (translationLength A * Real.sinh r) ≤
      OrbitSurface.area Γ S := hActual ▸ measure_mono hIn
  have hLen := (translationLength_pos A hA).le
  have h := ENNReal.toReal_mono hFinite hMeasure
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hLen (Real.sinh_nonneg_iff.mpr hr))] using h

/-- An actual projected Fermi half-band in a finite-area region has outer
angular length at most the area of the region plus the original waist. -/
theorem actual_embedded_half_band_outer_density_le
    (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (r : ℝ) (hr : 0 ≤ r)
    (S : Set (OrbitSurface Γ)) (hFinite : OrbitSurface.area Γ S ≠ ⊤)
    (hEmbed : InjOn (OrbitSurface.projection Γ) (axialClosedHalfCollarCell A hA r))
    (hIn : OrbitSurface.projection Γ '' axialClosedHalfCollarCell A hA r ⊆ S) :
    translationLength A * Real.cosh r ≤
      (OrbitSurface.area Γ S).toReal + translationLength A := by
  have hLen := (translationLength_pos A hA).le
  have ha := actual_embedded_half_band_area_le Γ A hA r hr S hFinite hEmbed hIn
  have hTerm : Real.cosh r ≤ Real.sinh r + 1 := by
    have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
    rw [← Real.cosh_sub_sinh] at h
    linarith
  calc
    translationLength A * Real.cosh r ≤ translationLength A * (Real.sinh r + 1) :=
      mul_le_mul_of_nonneg_left hTerm hLen
    _ ≤ _ := by
      rw [mul_add,mul_one]
      exact add_le_add ha le_rfl

/-- A finite-area region cannot contain an embedded physical half-band
at every distance from the same positive-length waist. -/
theorem exists_actual_half_band_failure
    (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (S : Set (OrbitSurface Γ)) (hFinite : OrbitSurface.area Γ S ≠ ⊤) :
    ∃ r > 0, ¬ (InjOn (OrbitSurface.projection Γ) (axialClosedHalfCollarCell A hA r) ∧
      OrbitSurface.projection Γ '' axialClosedHalfCollarCell A hA r ⊆ S) := by
  let ell := translationLength A
  let a := (OrbitSurface.area Γ S).toReal
  let r := Real.arsinh (a / ell + 1)
  have hℓ : 0 < ell := translationLength_pos A hA
  have har : 0 < a / ell + 1 := by
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    positivity
  have hr : 0 < r := Real.arsinh_pos_iff.mpr har
  refine ⟨r,hr,fun ⟨hEmbed,hIn⟩ => ?_⟩
  have h := actual_embedded_half_band_area_le Γ A hA r hr.le S hFinite hEmbed hIn
  change ell * Real.sinh r ≤ a at h
  rw [Real.sinh_arsinh, mul_add, mul_one, mul_div_cancel₀ _ hℓ.ne'] at h
  exact (lt_add_of_pos_right a hℓ).not_ge h

end WP.V5.Stage1.FermiCollar

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel

/-- The true horocyclic width divided by height equals the area of its
actual embedded period cell at every height with injective projection. -/
theorem area_projected_arbitrary_height_period_strip
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P : SL(2, ℝ)) (w Y : ℝ) (hY : 0 < Y)
    (hEmbed : InjOn (OrbitSurface.projection Γ)
      ((Homeomorph.smul P : ℍ ≃ₜ ℍ) '' horoballStrip w Y)) :
    OrbitSurface.area Γ
      (OrbitSurface.projection Γ '' ((Homeomorph.smul P : ℍ ≃ₜ ℍ) '' horoballStrip w Y)) =
      ENNReal.ofReal (w / Y) := by
  have hMeas := (Homeomorph.smul P : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr
    (measurableSet_horoballStrip w Y)
  rw [OrbitSurface.area_image Γ hMeas hEmbed]
  change volume ((Matrix.SpecialLinearGroup.mapGL ℝ P) • horoballStrip w Y) =
    ENNReal.ofReal (w / Y)
  rw [measure_smul, volume_horoballStrip w Y hY]

end WP.Geometry.HyperbolicCusps
