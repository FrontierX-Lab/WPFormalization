import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AnnularOrthogonality
import Papers.WP.Proof.Geometry.UnitCuspGeometry

/-! The normalized observation for the full length-at-most-one range of cusp annuli. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CuspFourier
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CuspObservation
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Pointwise

/-- The period rectangle has its literal Poincaré area, including both horizontal sides. -/
theorem physicalPeriodBand_area (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    volume (physicalPeriodBand a b) = ENNReal.ofReal (1 / a - 1 / b) := by
  let D := horoballStrip 1 a \ horoballStrip 1 b
  let S := physicalPeriodBand a b
  have hDS : D ⊆ S := by
    rintro z ⟨hz, hzb⟩
    exact ⟨hz.1, hz.2.le, le_of_not_gt (fun h => hzb ⟨hz.1, h⟩)⟩
  have hSD : S ⊆ D ∪ {z : ℍ | z.im = a} := by
    intro z hz
    by_cases h : z.im = a
    · exact Or.inr h
    · exact Or.inl ⟨⟨hz.1, lt_of_le_of_ne hz.2.1 (Ne.symm h)⟩,
        fun hz' => (not_lt_of_ge hz.2.2) hz'.2⟩
  calc
    volume S = volume D := by
      apply le_antisymm _ (measure_mono hDS)
      exact (measure_mono hSD).trans ((measure_union_le _ _).trans_eq
        (by rw [volume_horizontal_horocycle, add_zero]))
    _ = _ := by
      have hEn : volume (horoballStrip 1 b) ≠ ⊤ := by
        rw [volume_horoballStrip 1 b (ha.trans_le hab)]
        exact ENNReal.ofReal_ne_top
      have hsub : horoballStrip 1 b ⊆ horoballStrip 1 a :=
        fun _ hz => ⟨hz.1, hab.trans_lt hz.2⟩
      change volume (horoballStrip 1 a \ horoballStrip 1 b) = _
      rw [measure_sdiff hsub (measurableSet_horoballStrip 1 b).nullMeasurableSet hEn,
        volume_horoballStrip 1 a ha, volume_horoballStrip 1 b (ha.trans_le hab),
        ENNReal.ofReal_sub _ (q := 1 / b) (div_nonneg zero_le_one (ha.trans_le hab).le)]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (j : Fin C.count)

/-- Every closed height band between length-at-most-one horocycles has an
injective half-open period, including its lower horizontal boundary. -/
theorem unit_annulus_period_injOn (a b : ℝ) (ha : 1 ≤ a) :
    InjOn (OrbitSurface.projection Γ) (framedPhysicalBand (C.scaling j) a b) := by
  apply (actual_wide_cusp_period_injective Γ (C.scaling j) (C.generator j)
    (atlas_generator_primitive Γ C j) (atlas_generator_signed_frame Γ C j)
    (1/2) le_rfl).mono
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, ⟨hz.1, (by norm_num : (1/2 : ℝ) < 1).trans_le (ha.trans hz.2.1)⟩, rfl⟩

/-- The actual annulus has the area difference of its two horocycle lengths. -/
theorem unit_annulus_area (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ActualPDE.surfaceArea Γ (physicalCuspAnnulus Γ (C.scaling j) a b) =
      ENNReal.ofReal (1 / a - 1 / b) := by
  have hB : MeasurableSet (framedPhysicalBand (C.scaling j) a b) :=
    (Homeomorph.smul (C.scaling j) : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr
      (measurableSet_physicalPeriodBand a b)
  change OrbitSurface.area Γ (OrbitSurface.projection Γ '' framedPhysicalBand (C.scaling j) a b) = _
  rw [OrbitSurface.area_image Γ hB (unit_annulus_period_injOn Γ C j a b ha)]
  change volume ((Matrix.SpecialLinearGroup.mapGL ℝ (C.scaling j)) • physicalPeriodBand a b) = _
  rw [measure_smul]
  exact physicalPeriodBand_area a b (zero_lt_one.trans_le ha) hab

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The annulus is compact in the actual quotient, with the horizontal seam identified. -/
theorem unit_annulus_compact (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    IsCompact (physicalCuspAnnulus Γ (C.scaling j) a b) := by
  have ha₀ := zero_lt_one.trans_le ha
  rw [← actualCuspBand_eq_physicalCuspAnnulus Γ (C.generator j) (C.scaling j)
    (atlas_generator_signed_frame Γ C j) a b ha₀ (ha₀.trans_le hab)]
  exact isCompact_actualCuspBand Γ _ _ _ _ one_ne_zero _ _

/-- The original paper observation in the actual width-one cusp coordinates.
The height condition `1 ≤ a` permits an outer horocycle of length exactly one. -/
def unitCuspAnnulusObservation (a b : ℝ) (ha : 1 ≤ a) : ActualPDE.L2Space Γ :=
  let data := physical_annulus_measure_dictionary_of_embedded Γ (C.scaling j) a b
    (zero_lt_one.trans_le ha) (unit_annulus_period_injOn Γ C j a b ha)
  normalizedObservationL2 Γ (physicalCuspAnnulus Γ (C.scaling j) a b) data.1 data.2.1

theorem unit_annulus_observation_coe (a b : ℝ) (ha : 1 ≤ a) :
    unitCuspAnnulusObservation Γ C j a b ha =ᵐ[ActualPDE.surfaceArea Γ]
      ActualPDE.normalizedObservation Γ (physicalCuspAnnulus Γ (C.scaling j) a b) := by
  exact normalizedObservationL2_coe Γ _ _ _

theorem unit_annulus_observation_norm (a b : ℝ) (ha : 1 ≤ a) (hab : a < b) :
    ‖unitCuspAnnulusObservation Γ C j a b ha‖ = 1 := by
  apply normalizedObservationL2_norm
  rw [unit_annulus_area Γ C j a b ha hab.le]
  exact ENNReal.ofReal_pos.mpr
    (sub_pos.mpr (one_div_lt_one_div_of_lt (zero_lt_one.trans_le ha) hab))

/-- The original full unit-length-bounded annulus observation annihilates
the actual closed cuspidal subspace. -/
theorem unit_annulus_observation_cuspidal_orthogonal (a b : ℝ) (ha : 1 ≤ a) :
    unitCuspAnnulusObservation Γ C j a b ha ∈ (Cusps.cuspidalSubspace C)ᗮ :=
  embedded_physical_annulus_observation_cuspidal_orthogonal Γ C j a b
    (zero_lt_one.trans_le ha) (unit_annulus_period_injOn Γ C j a b ha)

/-- Different eigenvalues are allowed in the finite cuspidal combination. -/
theorem unit_annulus_cuspidal_eigencombination_zero (a b : ℝ) (ha : 1 ≤ a)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    {ι : Type*} [Fintype ι] (ell : ι → ℝ) (v : ι → ActualPDE.L2Space Γ)
    (coefficient : ι → ℂ) (hv : ∀ i, v i ∈ Cusps.cuspidalEigenspace C hG (ell i)) :
    inner ℂ (∑ i, coefficient i • v i) (unitCuspAnnulusObservation Γ C j a b ha) = 0 :=
  embedded_physical_annulus_cuspidal_eigencombination_zero Γ C j a b
    (zero_lt_one.trans_le ha) (unit_annulus_period_injOn Γ C j a b ha) hG ell v coefficient hv

end WP.V5.Stage1.CuspFourier
