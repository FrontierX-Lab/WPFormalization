import Papers.WP.Proof.Geometry.ActualClosedCuspTails
import Papers.WP.Proof.Geometry.ActualCuspArea
import Papers.WP.Proof.Geometry.SemiIdealBoundary
import Papers.WP.Proof.Geometry.CuspClassDeformations

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric MeasureTheory

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis

/-- The original signed period cancels against its actual displacement-cut height. -/
theorem signed_cusp_cut_height_normalization (q e : ℝ) (hq : q ≠ 0) (he : 0 < e) :
    |q| / Real.exp (cuspCutHeight q e) = 2 * Real.sinh e := by
  rw [cuspCutHeight, Real.exp_log
    (div_pos (abs_pos.mpr hq) (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he)))]
  field_simp [abs_ne_zero.mpr hq]

/-- An actual horizontal horocycle has zero Poincare area upstairs. -/
theorem volume_horizontal_horocycle (Y : ℝ) : volume {z : ℍ | z.im = Y} = 0 := by
  have hn : volume {z : ℂ | z.im = Y} = 0 := by
    have he : {z : ℂ | z.im = Y} =
        Complex.measurableEquivRealProd ⁻¹' ((univ : Set ℝ) ×ˢ {Y}) := by
      ext z
      simp [Complex.measurableEquivRealProd]
    rw [he, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod (measurableSet_singleton Y)).nullMeasurableSet]
    change (volume.prod volume) ((univ : Set ℝ) ×ˢ {Y}) = 0
    rw [Measure.prod_prod]
    simp
  exact WP.Geometry.HyperbolicGaussBonnet.volume_coe_preimage_null hn

/-- The real frame's constant log-height line remains null, with no sign restriction. -/
theorem volume_cusp_coordinate_level (P : SL(2, ℝ)) (r : ℝ) :
    volume {z : ℍ | (cuspCoordinates P z).2 = r} = 0 := by
  have he : {z : ℍ | (cuspCoordinates P z).2 = r} =
      (fun w : ℍ => P • w) '' {w : ℍ | w.im = Real.exp r} := by
    ext z
    constructor
    · intro hz
      refine ⟨P⁻¹ • z, ?_, by simp⟩
      change Real.log (P⁻¹ • z).im = r at hz
      have hh := congrArg Real.exp hz
      rwa [Real.exp_log (P⁻¹ • z).im_pos] at hh
    · rintro ⟨w, hw, rfl⟩
      change Real.log (P⁻¹ • (P • w)).im = r
      rw [inv_smul_smul, hw, Real.log_exp]
  rw [he]
  change volume ((Matrix.SpecialLinearGroup.mapGL ℝ P) •
    {w : ℍ | w.im = Real.exp r}) = 0
  rw [measure_smul, volume_horizontal_horocycle]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual projected frontier is null; countable deck saturation is retained. -/
theorem area_frontier_cuspRegion (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = Axial.AxisClassification.unipotent q ∨
      inFrame P γ = -Axial.AxisClassification.unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (hesmall : e < 1 / 4) :
    OrbitSurface.area Γ (frontier (cuspRegion Γ e γ)) = 0 := by
  have hn : volume {z : ℍ | dist z ((γ : SL(2, ℝ)) • z) = 2 * e} = 0 := by
    have hs : {z : ℍ | dist z ((γ : SL(2, ℝ)) • z) = 2 * e} =
        {z : ℍ | (cuspCoordinates P z).2 = cuspCutHeight q e} := by
      ext z
      exact parabolic_equal_displacement_coordinate_height P γ q hform hq e he z
    rw [hs]
    exact volume_cusp_coordinate_level P _
  have hpre : volume (OrbitSurface.projection Γ ⁻¹' frontier (cuspRegion Γ e γ)) = 0 := by
    rw [frontier_cuspRegion Γ γ hγ P q hform hq e he hesmall,
      range_actualHorocycle Γ γ P q hform hq e he, OrbitSurface.preimage_image_projection]
    apply measure_iUnion_null
    intro a
    rw [measure_smul]
    exact hn
  rw [OrbitSurface.area_apply Γ isClosed_frontier.measurableSet]
  exact measure_mono_null inter_subset_left hpre

/-- Exact original cusp-class area, using the actual signed fundamental period strip. -/
theorem area_cuspClassRegionAt (e : ℝ) (he : 0 < e) (hesmall : e ≤ 1 / 4)
    (c : ParabolicCuspClass Γ) :
    OrbitSurface.area Γ (cuspClassRegionAt Γ e c) = ENNReal.ofReal (2 * Real.sinh e) := by
  rw [cuspClassRegionAt_representative]
  exact area_projected_parabolic_horoball Γ _ (cuspClassPrimitive Γ c).property.1
    (cuspClassPrimitive Γ c).property.2.1 (cuspClassPrimitive Γ c).property.2.2 e he hesmall

theorem area_frontier_cuspClassRegionAt (e : ℝ) (he : 0 < e) (hesmall : e < 1 / 4)
    (c : ParabolicCuspClass Γ) : OrbitSurface.area Γ (frontier (cuspClassRegionAt Γ e c)) = 0 := by
  rw [cuspClassRegionAt_representative]
  exact area_frontier_cuspRegion Γ _ (cuspClassPrimitive Γ c).property
    (cuspClassFrame Γ c) (cuspClassShift Γ c) (cuspClassFrame_form Γ c)
    (cuspClassShift_ne_zero Γ c) e he hesmall

/-- Adding the genuine closed horocycle endpoint adds zero actual area. -/
theorem area_closure_cuspClassRegionAt (e : ℝ) (he : 0 < e) (hesmall : e < 1 / 4)
    (c : ParabolicCuspClass Γ) :
    OrbitSurface.area Γ (closure (cuspClassRegionAt Γ e c)) =
      ENNReal.ofReal (2 * Real.sinh e) := by
  have hh := measure_sdiff_null' (s₁ := closure (cuspClassRegionAt Γ e c))
    (measure_mono_null inter_subset_right (area_frontier_cuspClassRegionAt Γ e he hesmall c))
  rw [closure_sdiff_frontier, (isOpen_cuspClassRegionAt Γ e c).interior_eq] at hh
  exact hh.symm.trans (area_cuspClassRegionAt Γ e he hesmall.le c)

end WP.Geometry.HyperbolicCusps
