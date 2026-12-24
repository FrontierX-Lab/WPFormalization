import Papers.WP.Proof.Geometry.CyclicCollarArea

/-! A transverse band in the actual cyclic cover has exactly one longitudinal
period of physical hyperbolic area. Its interval may be closed at either end. -/

noncomputable section
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

open Classification

variable (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
variable [DiscreteTopology (Subgroup.zpowers A)] [IsCancelSMul (Subgroup.zpowers A) ℍ]

/-- Exact area of a measurable transverse slice in the genuine cyclic cover,
with the arclength translation period of the original generator. -/
theorem area_cyclic_transverse_slice (T : Set ℝ) (hT : MeasurableSet T) :
    OrbitSurface.area (Subgroup.zpowers A)
      (OrbitSurface.projection (Subgroup.zpowers A) '' {z | (coordinates A hA z).1 ∈ T}) =
      volume T * ENNReal.ofReal (translationLength A) := by
  let S := (coordinates A hA).symm '' (T ×ˢ Ico 0 (translationLength A))
  have hS (z : ℍ) : z ∈ S ↔ (coordinates A hA z).1 ∈ T ∧
      (coordinates A hA z).2 ∈ Ico 0 (translationLength A) := by
    change z ∈ (coordinates A hA).symm '' _ ↔ _
    rw [(coordinates A hA).symm.image_eq_preimage_symm]
    rfl
  have hI : InjOn (OrbitSurface.projection (Subgroup.zpowers A)) S := by
    intro x hx y hy he
    let W := range (hyperbolicAxis A hA)
    let w := max (infDist x W) (infDist y W) + 1
    have hxw : infDist x W < w := (le_max_left _ _).trans_lt (lt_add_one _)
    have hyw : infDist y W < w := (le_max_right _ _).trans_lt (lt_add_one _)
    exact projection_injOn_tubePeriodStrip A hA w
      ((mem_tubePeriodStrip A hA x w).mpr ⟨hxw, (hS x).mp hx |>.2⟩)
      ((mem_tubePeriodStrip A hA y w).mpr ⟨hyw, (hS y).mp hy |>.2⟩) he
  have hM : MeasurableSet S :=
    (coordinates A hA).symm.measurableEmbedding.measurableSet_image.mpr (hT.prod measurableSet_Ico)
  have hImage : OrbitSurface.projection (Subgroup.zpowers A) '' S =
      OrbitSurface.projection (Subgroup.zpowers A) '' {z | (coordinates A hA z).1 ∈ T} := by
    apply Subset.antisymm
    · rintro p ⟨z, hz, rfl⟩
      exact ⟨z, (hS z).mp hz |>.1, rfl⟩
    · rintro p ⟨z, hz, rfl⟩
      let n : ℤ := -toIcoDiv (translationLength_pos A hA) 0 (coordinates A hA z).2
      refine ⟨A ^ n • z, (hS _).mpr ?_, ?_⟩
      · rw [coordinates_zpow]
        refine ⟨hz, ?_⟩
        have h := toIcoMod_mem_Ico (translationLength_pos A hA) 0 (coordinates A hA z).2
        simpa [n, toIcoMod, zsmul_eq_mul, sub_eq_add_neg] using h
      · exact OrbitSurface.projection_smul (Subgroup.zpowers A)
          ⟨A ^ n, Subgroup.zpow_mem_zpowers A n⟩ z
  rw [← hImage, OrbitSurface.area_image (Subgroup.zpowers A) hM hI]
  change volume ((coordinates A hA).symm '' _) = _
  rw [volume_image_coordinates_symm A hA (hT.prod measurableSet_Ico)]
  change (volume.prod volume) _ = _
  rw [Measure.prod_prod, Real.volume_Ico, sub_zero]

/-- The exact closed outer cross section on the positive side of a genuine
waist contributes one physical period times the hyperbolic sine of its width. -/
theorem area_cyclic_positive_half_band (r : ℝ) :
    OrbitSurface.area (Subgroup.zpowers A) (OrbitSurface.projection (Subgroup.zpowers A) ''
      {z | 0 < (coordinates A hA z).1 ∧ (coordinates A hA z).1 ≤ Real.sinh r}) =
      ENNReal.ofReal (translationLength A * Real.sinh r) := by
  change OrbitSurface.area (Subgroup.zpowers A) (OrbitSurface.projection (Subgroup.zpowers A) ''
    {z | (coordinates A hA z).1 ∈ Ioc 0 (Real.sinh r)}) = _
  rw [area_cyclic_transverse_slice A hA (Ioc 0 (Real.sinh r)) measurableSet_Ioc,
    Real.volume_Ioc, sub_zero, mul_comm, ← ENNReal.ofReal_mul (translationLength_pos A hA).le]

/-- The exact closed outer cross section on the negative side uses the
same physical period and width. -/
theorem area_cyclic_negative_half_band (r : ℝ) :
    OrbitSurface.area (Subgroup.zpowers A) (OrbitSurface.projection (Subgroup.zpowers A) ''
      {z | -Real.sinh r ≤ (coordinates A hA z).1 ∧ (coordinates A hA z).1 < 0}) =
      ENNReal.ofReal (translationLength A * Real.sinh r) := by
  change OrbitSurface.area (Subgroup.zpowers A) (OrbitSurface.projection (Subgroup.zpowers A) ''
    {z | (coordinates A hA z).1 ∈ Ico (-Real.sinh r) 0}) = _
  rw [area_cyclic_transverse_slice A hA (Ico (-Real.sinh r) 0) measurableSet_Ico,
    Real.volume_Ico, zero_sub, neg_neg, mul_comm, ← ENNReal.ofReal_mul (translationLength_pos A hA).le]

end WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
