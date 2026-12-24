import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.Whole
import Papers.WP.Proof.Geometry.ActualFilledWeightArea.Whole

/-! The actual depth cut for Appendix N.2. On the same original surface
the finite-depth region has a source-uniform positive area multiplier.
All old area left out is computed exactly from the original cusp tails. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Manifold

namespace WP.V5.Spectral.ModifiedArea
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspPhysicalArea
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledWeightArea WP.V5.Geometry.ConformalNormal
open WP.V5.Local.ConformalWitness.CuspDiskFamily

/-- Physical cusp parameter at hyperbolic depth `τ` from the fixed
opening horocycle. Its circumference is multiplied by `exp (-τ)`. -/
def rootDepthParameter (τ : ℝ) : ℝ :=
  Real.arsinh (Real.sinh normInnerCut * Real.exp (-τ))

theorem root_depth_circumference (τ : ℝ) :
    2 * Real.sinh (rootDepthParameter τ) = capCircumference * Real.exp (-τ) := by
  rw [rootDepthParameter,Real.sinh_arsinh]
  ring

lemma root_depth_parameter_pos (τ : ℝ) : 0 < rootDepthParameter τ := by
  apply Real.sinh_pos_iff.mp
  rw [rootDepthParameter,Real.sinh_arsinh]
  exact mul_pos (Real.sinh_pos_iff.mpr normInnerCut_pos) (Real.exp_pos _)

lemma root_depth_parameter_le_inner (τ : ℝ) (hτ : 0 ≤ τ) :
    rootDepthParameter τ ≤ normInnerCut := by
  apply Real.sinh_le_sinh.mp
  rw [rootDepthParameter,Real.sinh_arsinh]
  exact mul_le_of_le_one_right (Real.sinh_pos_iff.mpr normInnerCut_pos).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hτ))

theorem root_depth_height (τ : ℝ) :
    uniformHeight (rootDepthParameter τ) = uniformHeight normInnerCut * Real.exp τ := by
  rw [uniformHeight,root_depth_circumference,Real.exp_neg,uniformHeight]
  field_simp [capCircumference_pos.ne', (Real.exp_pos τ).ne']

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance rootDominationDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance rootDominationFree : IsCancelSMul C.lift.group ℍ := C.free
local instance rootDominationMeasurable : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance rootDominationBorel : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- The actual fixed-depth deletion on the original unfilled quotient. -/
def rootDepthCore (τ : ℝ) : Set (OrbitSurface C.lift.group) :=
  uniformCore C (rootDepthParameter τ) (root_depth_parameter_pos τ)

lemma rootDepthCore_measurable (τ : ℝ) : MeasurableSet (rootDepthCore C τ) :=
  (uniform_core_closed C _ _).measurableSet

/-- Exact old-area loss, with the true complete labeled tail catalogue
and no loss from replacing it by a topological cusp count. -/
theorem old_deep_tail_mass (τ : ℝ) (hτ : 0 ≤ τ) :
    OrbitSurface.area C.lift.group (rootDepthCore C τ)ᶜ =
      ENNReal.ofReal ((n : ℝ) * capCircumference * Real.exp (-τ)) := by
  let e := rootDepthParameter τ
  have he : 0 < e := root_depth_parameter_pos τ
  have hes : e ≤ 1/4 := (root_depth_parameter_le_inner τ hτ).trans
    (normInnerCut_le_outer.trans (by norm_num))
  have hsplit := source_cusp_sum_measure C e he hes
  have hmass := congrArg (fun μ : Measure (OrbitSurface C.lift.group) => μ univ) hsplit
  simp only [Measure.finsetSum_apply,Measure.restrict_apply_univ] at hmass
  change OrbitSurface.area C.lift.group (uniformCore C e he)ᶜ = _
  rw [←hmass]
  have htail (j : Fin C.atlas.count) :
      OrbitSurface.area C.lift.group (cuspRegion C.lift.group e (C.atlas.generator j)) =
        ENNReal.ofReal (capCircumference * Real.exp (-τ)) := by
    rw [cuspRegion,area_projected_parabolic_horoball C.lift.group (C.atlas.generator j)
      (generator_primitive C j).1 (generator_abs_trace C j) (generator_primitive C j).2 e he hes]
    exact congrArg ENNReal.ofReal (root_depth_circumference τ)
  have hc : C.atlas.count = n := by
    have h := Fintype.card_congr C.labels
    simpa only [Fintype.card_fin] using h.symm
  simp only [htail,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hc]
  rw [show (n:ℝ)*capCircumference*Real.exp (-τ) =
      (n:ℝ)*(capCircumference*Real.exp (-τ)) from mul_assoc _ _ _,
    ENNReal.ofReal_mul (p := (n:ℝ)) (Nat.cast_nonneg n),ENNReal.ofReal_natCast]

/-- Below the fixed physical depth the new/old smooth density has a
positive lower bound chosen before the source and the number of cusps. -/
theorem old_modified_factor_lower_at_depth (τ : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ (Gamma : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Gamma n),
      let := C.discrete
      let := C.free
      ∀ q ∈ rootDepthCore C τ, a ≤ oldModifiedFactor C q := by
  let e := rootDepthParameter τ
  let Y := uniformHeight normInnerCut
  let U := max (uniformHeight e - Y) 0
  let ψ (u : ℝ) := (CuspDisk.density capCircumference u * (Y+u))^2
  have hY : 0 < Y := uniform_height_pos _ normInnerCut_pos
  have hψ : ContinuousOn ψ (Icc 0 U) := by
    apply ContinuousOn.pow
    refine ContinuousOn.mul ?_ (continuous_const.add continuous_id).continuousOn
    intro u hu
    have hpos : 0 < 1 + capCircumference*u :=
      add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg capCircumference_pos.le hu.1)
    exact (CuspDisk.density_smooth_at _ _ hpos.ne').continuousAt.continuousWithinAt
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨0,le_rfl,le_max_right _ _⟩ : (Icc (0:ℝ) U).Nonempty) hψ
  have hψpos : 0 < ψ u := sq_pos_of_pos
    (mul_pos (CuspDisk.density_positive _ _) (add_pos_of_pos_of_nonneg hY hu.1))
  refine ⟨min (ψ u) 1,lt_min hψpos zero_lt_one,?_⟩
  intro Gamma n C
  let := C.discrete
  let := C.free
  dsimp only
  intro q hq
  have hinfl : capFactor C q ≤ oldModifiedFactor C q := by
    exact le_mul_of_one_le_right (capFactor_positive C q).le (GlobalCollarFactor.globalFactor_ge_one C q)
  apply le_trans _ hinfl
  by_cases hinner : ∃ j : Fin C.atlas.count, q ∈ cuspRegion C.lift.group normInnerCut (C.atlas.generator j)
  · obtain ⟨j,hj⟩ := hinner
    rw [capFactor_eq_relative_on_inner C j q hj]
    rw [←projected_strip_image C j normInnerCut normInnerCut_pos Y] at hj
    obtain ⟨p,hp,rfl⟩ := hj
    have ht : 0 ≤ p.2 := by
      have h := hp.2
      change Y < Y+p.2 at h
      linarith
    have hcut : Y+p.2 ≤ uniformHeight e := by
      by_contra hh
      have hp' : p ∈ parameterStrip e Y := ⟨hp.1,lt_of_not_ge hh⟩
      have hbad : projectedPhysical C j Y p ∈ cuspRegion C.lift.group e (C.atlas.generator j) := by
        rw [←projected_strip_image C j e (root_depth_parameter_pos τ) Y]
        exact mem_image_of_mem _ hp'
      apply hq
      apply mem_iUnion.mpr
      exact ⟨j,(uniform_tail_range C j e (root_depth_parameter_pos τ)).symm ▸ hbad⟩
    have hU : p.2 ≤ U := (le_sub_iff_add_le.mpr (by simpa only [add_comm] using hcut)).trans
      (le_max_left _ _)
    rw [relativeFactor_physical_point C j p.1 p.2 ht]
    exact (min_le_left _ _).trans (hmin ⟨ht,hU⟩)
  · rw [capFactor_eq_one C q (fun j hj => hinner ⟨j,hj⟩)]
    exact min_le_right _ _

/-- The original hyperbolic mass on the same filled surface, assigning
zero mass to each added center. -/
def oldFilledMeasure : Measure (FilledPoint C.lift.group) :=
  Measure.map (oldPoint C.lift.group) (OrbitSurface.area C.lift.group)

/-- Actual contribution of original points past the specified depth to the
filled surface. This is the sole error measure in (N.5). -/
def oldFilledTailMeasure (τ : ℝ) : Measure (FilledPoint C.lift.group) :=
  Measure.map (oldPoint C.lift.group) ((OrbitSurface.area C.lift.group).restrict (rootDepthCore C τ)ᶜ)

theorem old_filled_tail_mass (τ : ℝ) (hτ : 0 ≤ τ) :
    oldFilledTailMeasure C τ univ =
      ENNReal.ofReal ((n : ℝ) * capCircumference * Real.exp (-τ)) := by
  rw [oldFilledTailMeasure,Measure.map_apply (continuous_oldPoint C.lift.group).measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,old_deep_tail_mass C τ hτ]

/-- Old and new root mass are compared on the SAME filled surface. The
constant is uniform in every source and the separate error measure is
exactly the deleted original deep tail. -/
theorem old_filled_measure_le_scaled_at_depth (τ : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Gamma : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Gamma n),
      let := C.discrete
      let := C.free
      let : MeasurableSpace (FilledPoint C.lift.group) := borel _
      oldFilledMeasure C ≤ ENNReal.ofReal B • filledModifiedMeasure C + oldFilledTailMeasure C τ := by
  obtain ⟨a,ha,hfactor⟩ := old_modified_factor_lower_at_depth τ
  refine ⟨a⁻¹,inv_pos.mpr ha,?_⟩
  intro Gamma n C
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  let : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩
  let K := rootDepthCore C τ
  let μ := OrbitSurface.area C.lift.group
  let w (q : OrbitSurface C.lift.group) := ENNReal.ofReal (oldModifiedFactor C q)
  let b := ENNReal.ofReal a⁻¹
  have hw : Measurable w := (oldModifiedFactor_smooth C).continuous.measurable.ennreal_ofReal
  have hK : MeasurableSet K := rootDepthCore_measurable C τ
  have hcore : μ.restrict K ≤ b • modifiedOldMeasure C := by
    rw [modified_old_measure_eq_smooth_density,←withDensity_smul b hw]
    calc
      μ.restrict K = (μ.restrict K).withDensity 1 := withDensity_one.symm
      _ ≤ (μ.restrict K).withDensity (b • w) := by
        apply withDensity_mono
        filter_upwards [ae_restrict_mem hK] with q hq
        change 1 ≤ b * w q
        have hmul := mul_le_mul' (le_refl b) (ENNReal.ofReal_le_ofReal (hfactor Gamma n C q hq))
        rw [show b * ENNReal.ofReal a = 1 by
          dsimp only [b]
          rw [ENNReal.ofReal_inv_of_pos ha,ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]] at hmul
        exact hmul
      _ ≤ μ.withDensity (b • w) := by
        rw [←restrict_withDensity hK]
        exact Measure.restrict_le_self
  have htotal : μ ≤ b • modifiedOldMeasure C + μ.restrict Kᶜ := by
    calc
      μ = μ.restrict K + μ.restrict Kᶜ := (Measure.restrict_add_restrict_compl hK).symm
      _ ≤ _ := add_le_add hcore le_rfl
  have hm := (continuous_oldPoint C.lift.group).measurable
  have h := Measure.map_mono htotal hm
  rw [Measure.map_add _ _ hm,Measure.map_smul _ hm.aemeasurable] at h
  exact h

/-- Fixed-depth estimate before averaging the original moduli laws.
The new integral uses the actual Riemannian area of the constructed
filled surface. -/
theorem old_filled_test_le_scaled_at_depth (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Gamma : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Gamma n),
      let := C.discrete
      let := C.free
      let : MeasurableSpace (FilledPoint C.lift.group) := borel _
      ∀ F : FilledPoint C.lift.group → ℝ≥0∞, (∀ p, F p ≤ 1) →
        (∫⁻ p, F p ∂oldFilledMeasure C) ≤
          ENNReal.ofReal B * (∫⁻ p, F p ∂areaMeasure (actualWeight C)) +
            ENNReal.ofReal ((n : ℝ) * capCircumference * Real.exp (-τ)) := by
  obtain ⟨B,hB,hdom⟩ := old_filled_measure_le_scaled_at_depth τ
  refine ⟨B,hB,?_⟩
  intro Gamma n C
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  dsimp only
  intro F hF
  calc
    _ ≤ ∫⁻ p, F p ∂(ENNReal.ofReal B • filledModifiedMeasure C + oldFilledTailMeasure C τ) :=
      lintegral_mono' (hdom Gamma n C) le_rfl
    _ = ENNReal.ofReal B * (∫⁻ p, F p ∂filledModifiedMeasure C) +
        ∫⁻ p, F p ∂oldFilledTailMeasure C τ := by
      rw [lintegral_add_measure,lintegral_smul_measure,smul_eq_mul]
    _ ≤ _ := by
      rw [actual_weight_area_eq_modified_measure]
      apply add_le_add le_rfl
      apply (lintegral_mono hF).trans_eq
      simp only [lintegral_const,one_mul,old_filled_tail_mass C τ hτ]

end WP.V5.Spectral.ModifiedArea
