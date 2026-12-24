import Papers.WP.Proof.Geometry.ActualDomainWeakDensity.ActualCallerCellWeakEnergy
import Papers.WP.Proof.Geometry.ActualDomainInjectiveCell.PhysicalAreaCellL2
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialCellEnergy
import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.CylinderH1TraceBound
import Papers.WP.Proof.Geometry.ActualNeumannOuterCoefficients.OriginalOuterExtension
import Papers.WP.Proof.Geometry.ActualPeriodicWeakGradients.PeriodicWeakRepresentatives
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedCylinderH1Trace
import Papers.WP.Proof.Spectral.ActualGeneralCuspNorm.Source
import Papers.WP.Proof.Spectral.ActualFormAlgebra.Triangle

/-! Strong approximation and boundary traces on the original primitive Fermi chart. -/

noncomputable section

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.V5.Task2.CriticalMoving WP.V5.DenseSpectral.ActualDualEnergy

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Pullback from the original surface in the same primitive chart as the Q.8 observations. -/
def originalPrimitivePullback (c : Classes.Primitive Γ)
    (u : ActualPDE.Surface Γ → ℂ) (p : Plane) : ℂ :=
  u (OrbitSurface.projection Γ ((actualPrimitiveFermiChart Γ c).symm p))

omit [DiscreteTopology Γ] in
private theorem originalPrimitivePullback_chart (c : Classes.Primitive Γ)
    (u : ActualPDE.Surface Γ → ℂ) :
    originalPrimitivePullback Γ c u =
      (planeLift Γ u ∘ moebiusPlane (actualCutLiftFrame Γ c 1)) ∘
        fermiPlane (Classes.length Γ c) := by
  funext p
  unfold originalPrimitivePullback
  simp only [Function.comp_apply]
  rw [show fermiPlane (Classes.length Γ c) p =
    ((fermiPoint p.1 (Classes.length Γ c * p.2)).re,
      (fermiPoint p.1 (Classes.length Γ c * p.2)).im) from rfl, moebiusPlane_actual]
  let z := actualCutLiftFrame Γ c 1 • fermiPoint p.1 (Classes.length Γ c * p.2)
  change u (OrbitSurface.projection Γ ((actualPrimitiveFermiChart Γ c).symm p)) =
    planeLift Γ u (z.re, z.im)
  have hz : (actualPrimitiveFermiChart Γ c).symm p = z := by
    rw [actualPrimitiveFermiChart_inverse_frame]
    simp [z, actualCutLiftFrame, classAxisFrame]
  rw [hz]
  exact (actual_complex_lift_projection Γ u z).symm

omit [DiscreteTopology Γ] in
private theorem originalPrimitiveChart_eq_cut (c : Classes.Primitive Γ) (p : Plane) :
    (actualCutLiftFermiChart Γ c 1).symm p = (actualPrimitiveFermiChart Γ c).symm p := by
  rw [actualCutLiftFermiChart_symm]
  simp

omit [DiscreteTopology Γ] in
private theorem originalPrimitivePullback_periodic (c : Classes.Primitive Γ)
    (u : ActualPDE.Surface Γ → ℂ) : cylinderPeriodic (originalPrimitivePullback Γ c u) := by
  intro r theta
  unfold originalPrimitivePullback
  rw [← originalPrimitiveChart_eq_cut, ← originalPrimitiveChart_eq_cut,
    actualCutLiftFermiChart_symm_add_one Γ c 1 (r, theta)]
  exact congrArg u (OrbitSurface.projection_smul Γ (cutLiftGenerator Γ c 1) _)

private theorem originalPrimitivePullback_C1 (c : Classes.Primitive Γ)
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) :
    ContDiff ℝ 1 (originalPrimitivePullback Γ c u) := by
  rw [originalPrimitivePullback_chart]
  apply contDiffOn_univ.mp
  refine ((actual_smooth_plane_C1 Γ u hu).comp (contDiffOn_moebiusPlane _) ?_).comp
    (original_contDiff_fermiPlane _).contDiffOn ?_
  · exact moebiusPlane_maps_upper _
  · exact fun p _ => (fermiPoint p.1 (Classes.length Γ c * p.2)).im_pos

private theorem originalPrimitivePeriodCell_preserving
    (c : Classes.Primitive Γ) (lo hi : ℝ)
    (hc : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hwidth : ∀ r ∈ Icc lo hi, |r| < Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2))) :
    let S := (actualCutLiftFermiChart Γ c 1).symm '' (Ioo lo hi ×ˢ Ico (0 : ℝ) 1)
    MeasurePreserving (OrbitSurface.projection Γ ∘ (actualCutLiftFermiChart Γ c 1).symm)
      ((physicalFermiArea (Classes.length Γ c)).restrict (Ioo lo hi ×ˢ Ico (0 : ℝ) 1))
      ((OrbitSurface.area Γ).restrict (OrbitSurface.projection Γ '' S)) := by
  let e := actualCutLiftFermiChart Γ c 1
  let S := e.symm '' (Ioo lo hi ×ˢ Ico (0 : ℝ) 1)
  have hS : MeasurableSet S := e.symm.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Ioo.prod measurableSet_Ico)
  have hj := (actual_lift_closed_cell_projection_inj Γ c 1 hc lo hi hwidth).mono
    (image_mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))
  have he := (actualCutLiftFermiChart_symm_measurePreserving Γ c 1).restrict_preimage hS
  rw [preimage_image_eq _ e.symm.injective] at he
  exact (OrbitSurface.measurePreserving_projection_area_restrict Γ hS hj).comp he

private theorem cylinderMeasure_eq_open_half (lo hi : ℝ) :
    cylinderMeasure lo hi = (volume : Measure Plane).restrict (Ioo lo hi ×ˢ Ico (0 : ℝ) 1) := by
  unfold cylinderMeasure cylinderCell
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    restrict_Ico_eq_restrict_Icc]

theorem originalPrimitivePullback_memLp_bound
    (c : Classes.Primitive Γ) (lo hi : ℝ)
    (hc : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hwidth : ∀ r ∈ Icc lo hi, |r| < Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2)))
    (u : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (OrbitSurface.area Γ)) :
    MemLp (originalPrimitivePullback Γ c u) 2 (cylinderMeasure lo hi) ∧
    eLpNorm (originalPrimitivePullback Γ c u) 2 (cylinderMeasure lo hi) ≤
      ENNReal.ofReal (Classes.length Γ c)⁻¹ ^ (1 / 2 : ℝ) *
        eLpNorm u 2 (OrbitSurface.area Γ) := by
  let ell := Classes.length Γ c
  let cell := Ioo lo hi ×ˢ Ico (0 : ℝ) 1
  let S := (actualCutLiftFermiChart Γ c 1).symm '' cell
  let μ := (OrbitSurface.area Γ).restrict (OrbitSurface.projection Γ '' S)
  have h := originalPrimitivePeriodCell_preserving Γ c lo hi hc hwidth
  have hcomp : originalPrimitivePullback Γ c u =
      u ∘ (OrbitSurface.projection Γ ∘ (actualCutLiftFermiChart Γ c 1).symm) := by
    funext p
    rw [originalPrimitivePullback, Function.comp_apply, Function.comp_apply,
      originalPrimitiveChart_eq_cut]
  have hmass : MemLp (originalPrimitivePullback Γ c u) 2
      ((physicalFermiArea ell).restrict cell) := by
    rw [hcomp]
    exact (hu.mono_measure Measure.restrict_le_self).comp_measurePreserving h
  have hdom := Measure.restrict_mono_measure (s := cell)
    (volume_le_scaled_physicalFermiArea ell (Classes.length_pos Γ c))
  rw [Measure.restrict_smul] at hdom
  rw [cylinderMeasure_eq_open_half]
  refine ⟨hmass.of_measure_le_smul ENNReal.ofReal_ne_top hdom, ?_⟩
  calc
    _ ≤ ENNReal.ofReal ell⁻¹ ^ (1 / 2 : ℝ) *
        eLpNorm (originalPrimitivePullback Γ c u) 2 ((physicalFermiArea ell).restrict cell) := by
      simpa [ENNReal.smul_def] using eLpNorm_le_of_measure_le_smul (p := 2)
        (f := originalPrimitivePullback Γ c u) hdom
    _ = ENNReal.ofReal ell⁻¹ ^ (1 / 2 : ℝ) * eLpNorm u 2 μ := by
      have hμ := hu.mono_measure (show μ ≤ OrbitSurface.area Γ from Measure.restrict_le_self)
      rw [hcomp, eLpNorm_comp_measurePreserving hμ.aestronglyMeasurable h]
    _ ≤ _ := by
      have hnorm := eLpNorm_mono_measure (p := 2) u
        (show μ ≤ OrbitSurface.area Γ from Measure.restrict_le_self)
      gcongr

/-- The bona fide weak function has the same weighted mass in its
physical Fermi period cell and on the corresponding quotient collar. -/
theorem originalPrimitive_framed_mass_integral_eq
    (c : Classes.Primitive Γ) (lo hi : ℝ)
    (hc : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hwidth : ∀ r ∈ Icc lo hi, |r| < Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2)))
    (u : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (OrbitSurface.area Γ)) :
    let ell := Classes.length Γ c
    let S := (actualCutLiftFermiChart Γ c 1).symm '' (Ioo lo hi ×ˢ Ico (0 : ℝ) 1)
    (∫ z in OrbitSurface.projection Γ '' S, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) =
      ∫ p, ell * Real.cosh p.1 * ‖originalPrimitivePullback Γ c u p‖ ^ 2 ∂modeCellMeasure lo hi := by
  dsimp only
  let ell := Classes.length Γ c
  let cell := Ioo lo hi ×ˢ Ico (0 : ℝ) 1
  let T := OrbitSurface.projection Γ ∘ (actualCutLiftFermiChart Γ c 1).symm
  let U := OrbitSurface.projection Γ '' ((actualCutLiftFermiChart Γ c 1).symm '' cell)
  have hT := originalPrimitivePeriodCell_preserving Γ c lo hi hc hwidth
  have hmeas : AEStronglyMeasurable (fun z => ‖u z‖ ^ 2)
      (Measure.map T ((physicalFermiArea ell).restrict cell)) := by
    rw [hT.map_eq]
    exact ((hu.mono_measure Measure.restrict_le_self).aestronglyMeasurable.norm.pow 2)
  change (∫ z in U, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) = _
  rw [← hT.map_eq, integral_map hT.measurable.aemeasurable hmeas]
  simp only [Function.comp_apply, originalPrimitiveChart_eq_cut]
  unfold physicalFermiArea
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _
    (measurableSet_Ioo.prod measurableSet_Ico)]
  have hcell : (volume : Measure Plane).restrict cell = modeCellMeasure lo hi :=
    (cylinderMeasure_eq_open_half lo hi).symm
  rw [show (volume : Measure Plane).restrict (Ioo lo hi ×ˢ Ico (0 : ℝ) 1) =
    modeCellMeasure lo hi from hcell]
  apply integral_congr_ae
  filter_upwards with p
  change (ENNReal.ofReal (ell * Real.cosh p.1)).toReal *
    ‖originalPrimitivePullback Γ c u p‖ ^ 2 = _
  rw [ENNReal.toReal_ofReal (mul_nonneg (Classes.length_pos Γ c).le (Real.cosh_pos _).le)]

private theorem originalPrimitive_energy_bound
    (c : Classes.Primitive Γ) (lo hi : ℝ)
    (hc : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hwidth : ∀ r ∈ Icc lo hi, |r| < Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2)))
    (u : ActualPDE.Surface Γ → ℂ) (gx gy : Plane → ℂ) (hw : IsWeakGradient Γ u gx gy) :
    (∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity (Classes.length Γ c)
        (framedFermiWeakGradientX (actualCutLiftFrame Γ c 1) (Classes.length Γ c) gx gy)
        (framedFermiWeakGradientY (actualCutLiftFrame Γ c 1) (Classes.length Γ c) gx gy) p)
        ∂cylinderMeasure lo hi) ≤ gradientEnergy Γ gx gy := by
  rw [show cylinderMeasure lo hi = modeCellMeasure lo hi from rfl,
    ← actual_lift_open_cell_weak_energy_eq Γ c 1]
  let e := actualCutLiftFermiChart Γ c 1
  let S := e.symm '' (Ioo lo hi ×ˢ Ico (0 : ℝ) 1)
  have hS : MeasurableSet S := e.symm.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Ioo.prod measurableSet_Ico)
  have hj := (actual_lift_closed_cell_projection_inj Γ c 1 hc lo hi hwidth).mono
    (image_mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))
  exact actual_injective_lintegral_le_fundamentalDomain Γ S hS hj _
    (actual_whole_weak_density_aemeasurable Γ u gx gy hw)
    (actual_whole_weak_density_deck_invariant Γ u gx gy hw)

omit [DiscreteTopology Γ] in
theorem originalPrimitive_weakGradient (c : Classes.Primitive Γ) (lo hi : ℝ)
    (u : ActualPDE.Surface Γ → ℂ) (gx gy : Plane → ℂ) (hw : IsWeakGradient Γ u gx gy) :
    WeakGradientOn (openCylinder lo hi) (originalPrimitivePullback Γ c u)
      (framedFermiWeakGradientX (actualCutLiftFrame Γ c 1) (Classes.length Γ c) gx gy)
      (framedFermiWeakGradientY (actualCutLiftFrame Γ c 1) (Classes.length Γ c) gx gy) := by
  rw [originalPrimitivePullback_chart]
  apply actual_framed_fermi_weak_pullback _ _ _ _ (Classes.length_pos Γ c).ne'
    (isOpen_lt continuous_const continuous_snd) Subset.rfl _ _ gx gy hw
  exact fun p _ => moebiusPlane_maps_upper _ (fermiPoint p.1 (Classes.length Γ c * p.2)).im_pos

private theorem cylinder_derivative_norms_sq_le (ell lo hi : ℝ) (hell : 0 < ell)
    (gx gy : Plane → ℂ) (hx : AEStronglyMeasurable gx (cylinderMeasure lo hi))
    (hy : AEStronglyMeasurable gy (cylinderMeasure lo hi)) :
    let D := ∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell gx gy p)
      ∂cylinderMeasure lo hi
    eLpNorm gx 2 (cylinderMeasure lo hi) ^ (2 : ℕ) ≤ ENNReal.ofReal ell⁻¹ * D ∧
    eLpNorm gy 2 (cylinderMeasure lo hi) ^ (2 : ℕ) ≤
      ENNReal.ofReal (ell * Real.cosh (|lo| + |hi|)) * D := by
  have hnorm (g : Plane → ℂ) (hg : AEStronglyMeasurable g (cylinderMeasure lo hi)) :
      eLpNorm g 2 (cylinderMeasure lo hi) ^ (2 : ℕ) =
        ∫⁻ p, ENNReal.ofReal (‖g p‖ ^ 2) ∂cylinderMeasure lo hi := by
    simpa [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
      eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hg
  dsimp only
  have hw (p : Plane) : 0 < ell * Real.cosh p.1 := mul_pos hell (Real.cosh_pos p.1)
  constructor
  · rw [hnorm gx hx, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro p
    dsimp only
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hell.le)]
    apply ENNReal.ofReal_le_ofReal
    have hweight := mul_le_mul_of_nonneg_left (Real.one_le_cosh p.1) hell.le
    have hlow : ell * ‖gx p‖ ^ 2 ≤ cylinderWeakPhysicalDensity ell gx gy p := by
      refine (mul_le_mul_of_nonneg_right (?_ : ell ≤ ell * Real.cosh p.1) (sq_nonneg _)).trans ?_
      · simpa only [mul_one] using hweight
      · exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (hw p).le) (sq_nonneg _))
    calc
      ‖gx p‖ ^ 2 = ell⁻¹ * (ell * ‖gx p‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hell.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hell.le)
  · rw [hnorm gy hy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
    have hM : 0 ≤ ell * Real.cosh (|lo| + |hi|) := (hw (|lo| + |hi|, 0)).le
    rw [← ENNReal.ofReal_mul hM]
    apply ENNReal.ofReal_le_ofReal
    have hr : |p.1| ≤ |lo| + |hi| := by
      apply abs_le.mpr
      constructor <;> linarith [hp.1.1, hp.1.2, le_abs_self lo, le_abs_self hi,
        neg_abs_le lo, neg_abs_le hi, abs_nonneg lo, abs_nonneg hi]
    have htop : ell * Real.cosh p.1 ≤ ell * Real.cosh (|lo| + |hi|) := by
      refine mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr ?_) hell.le
      simpa only [abs_of_nonneg (add_nonneg (abs_nonneg lo) (abs_nonneg hi))] using hr
    calc
      ‖gy p‖ ^ 2 = (ell * Real.cosh p.1) * ((ell * Real.cosh p.1)⁻¹ * ‖gy p‖ ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ (hw p).ne', one_mul]
      _ ≤ (ell * Real.cosh p.1) * cylinderWeakPhysicalDensity ell gx gy p :=
        mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (mul_nonneg (hw p).le (sq_nonneg _))) (hw p).le
      _ ≤ _ := mul_le_mul_of_nonneg_right htop
        (cylinderWeakPhysicalDensity_nonneg ell hell gx gy p)

private theorem originalPrimitive_derivative_norms_sq_le
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (c : Classes.Primitive Γ) (lo hi : ℝ)
    (hc : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hwidth : ∀ r ∈ Icc lo hi, |r| < Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2)))
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) :
    let ell := Classes.length Γ c
    let w := originalPrimitivePullback Γ c u
    eLpNorm (cylinderDX w) 2 (cylinderMeasure lo hi) ^ (2 : ℕ) ≤
      ENNReal.ofReal ell⁻¹ * energy Γ hG (hu.2.toLp u) ∧
    eLpNorm (cylinderDY w) 2 (cylinderMeasure lo hi) ^ (2 : ℕ) ≤
      ENNReal.ofReal (ell * Real.cosh (|lo| + |hi|)) * energy Γ hG (hu.2.toLp u) := by
  let w := originalPrimitivePullback Γ c u
  let DX := fun p => fderiv ℝ (planeLift Γ u) p (1, 0)
  let DY := fun p => fderiv ℝ (planeLift Γ u) p (0, 1)
  let gx := framedFermiWeakGradientX (actualCutLiftFrame Γ c 1) (Classes.length Γ c) DX DY
  let gy := framedFermiWeakGradientY (actualCutLiftFrame Γ c 1) (Classes.length Γ c) DX DY
  have hO : IsOpen (openCylinder lo hi) :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hw := actual_C1_plane_weak_gradient Γ u (actual_smooth_plane_C1 Γ u hu)
  have hlocal : WeakGradientOn (openCylinder lo hi) w gx gy :=
    originalPrimitive_weakGradient Γ c lo hi u DX DY hw
  have hC := originalPrimitivePullback_C1 Γ c u hu
  obtain ⟨hxe, hye⟩ := weakGradientOn_unique hO
    (weakGradientOn_of_C1 hO _ hC.contDiffOn) hlocal
  have hx : cylinderDX w =ᵐ[cylinderMeasure lo hi] gx := cylinder_strip_ae_on_cell hxe
  have hy : cylinderDY w =ᵐ[cylinderMeasure lo hi] gy := cylinder_strip_ae_on_cell hye
  have hX : AEStronglyMeasurable (cylinderDX w) (cylinderMeasure lo hi) :=
    ((hC.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hY : AEStronglyMeasurable (cylinderDY w) (cylinderMeasure lo hi) :=
    ((hC.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hlocalBound := cylinder_derivative_norms_sq_le (Classes.length Γ c) lo hi
    (Classes.length_pos Γ c) gx gy (hX.congr hx) (hY.congr hy)
  have hE := originalPrimitive_energy_bound Γ c lo hi hc hwidth u DX DY hw
  have hEeq : energy Γ hG (hu.2.toLp u) = gradientEnergy Γ DX DY :=
    actual_smooth_closed_form_energy Γ hG u hu
  dsimp only
  rw [eLpNorm_congr_ae hx, eLpNorm_congr_ae hy, hEeq]
  exact ⟨hlocalBound.1.trans (by gcongr), hlocalBound.2.trans (by gcongr)⟩

omit [DiscreteTopology Γ] in
private theorem originalPrimitive_sub (c : Classes.Primitive Γ)
    (f g : ActualPDE.Surface Γ → ℂ) :
    originalPrimitivePullback Γ c (f - g) =
      originalPrimitivePullback Γ c f - originalPrimitivePullback Γ c g := rfl

private theorem originalPrimitive_derivative_differences_sq_le
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (c : Classes.Primitive Γ) (lo hi : ℝ)
    (hc : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hwidth : ∀ r ∈ Icc lo hi, |r| < Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2)))
    (f g : ActualPDE.Surface Γ → ℂ) (hf : ActualPDE.IsSmoothSquareIntegrable Γ f)
    (hg : ActualPDE.IsSmoothSquareIntegrable Γ g) :
    let ell := Classes.length Γ c
    let a := originalPrimitivePullback Γ c f
    let b := originalPrimitivePullback Γ c g
    let E := energy Γ hG (hf.2.toLp f - hg.2.toLp g)
    eLpNorm (cylinderDX a - cylinderDX b) 2 (cylinderMeasure lo hi) ^ (2 : ℕ) ≤
      ENNReal.ofReal ell⁻¹ * E ∧
    eLpNorm (cylinderDY a - cylinderDY b) 2 (cylinderMeasure lo hi) ^ (2 : ℕ) ≤
      ENNReal.ofReal (ell * Real.cosh (|lo| + |hi|)) * E := by
  have hfg : ActualPDE.IsSmoothSquareIntegrable Γ (f - g) := by
    refine ⟨?_, hf.2.sub hg.2⟩
    have hlift : ActualPDE.zeroExtendedLift Γ (f - g) =
        ActualPDE.zeroExtendedLift Γ f - ActualPDE.zeroExtendedLift Γ g := by
      funext z
      by_cases hz : 0 < z.im <;> simp [ActualPDE.zeroExtendedLift, hz]
    rw [hlift]
    exact hf.1.sub hg.1
  have h := originalPrimitive_derivative_norms_sq_le Γ hG c lo hi hc hwidth (f - g) hfg
  dsimp only at h ⊢
  rw [MemLp.toLp_sub hf.2 hg.2, originalPrimitive_sub] at h
  convert h using 2 <;>
    apply congrArg (fun w : Plane → ℂ => eLpNorm w 2 (cylinderMeasure lo hi) ^ (2 : ℕ)) <;>
    funext p <;> simp only [cylinderDX, cylinderDY, Pi.sub_apply] <;>
    rw [fderiv_sub ((originalPrimitivePullback_C1 Γ c f hf).differentiable (by simp) p)
      ((originalPrimitivePullback_C1 Γ c g hg).differentiable (by simp) p), sub_apply]

private theorem tendsto_zero_of_sq_le {ι : Type*} {l : Filter ι} {a E : ι → ℝ≥0∞}
    {K : ℝ≥0∞} (hK : K ≠ ⊤) (hE : Tendsto E l (𝓝 0))
    (ha : ∀ i, a i ^ (2 : ℕ) ≤ K * E i) : Tendsto a l (𝓝 0) := by
  have hlim : Tendsto (fun i => K * E i) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := K) hE (Or.inr hK)
  have hsq : Tendsto (fun i => a i ^ (2 : ℕ)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall ha)
  convert hsq.ennrpow_const (1 / 2 : ℝ) using 1
  · funext i
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  · norm_num

private theorem originalPrimitivePullback_L2_tendsto
    (c : Classes.Primitive Γ) (lo hi : ℝ)
    (hc : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hwidth : ∀ r ∈ Icc lo hi, |r| < Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2)))
    (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 (OrbitSurface.area Γ))
    (F : ℕ → ActualPDE.Surface Γ → ℂ)
    (hF : ∀ n, ActualPDE.IsSmoothSquareIntegrable Γ (F n))
    (hMass : Tendsto (fun n => (hF n).2.toLp (F n)) atTop (𝓝 (hf.toLp f))) :
    Tendsto (fun n => eLpNorm (originalPrimitivePullback Γ c (F n) -
      originalPrimitivePullback Γ c f) 2 (cylinderMeasure lo hi)) atTop (𝓝 0) := by
  have topMass : Tendsto (fun n => eLpNorm (F n - f) 2 (OrbitSurface.area Γ)) atTop (𝓝 0) := by
    simpa only [Lp.edist_toLp_toLp] using tendsto_iff_edist_tendsto_0.mp hMass
  have hK : ENNReal.ofReal (Classes.length Γ c)⁻¹ ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hlim : Tendsto (fun n => ENNReal.ofReal (Classes.length Γ c)⁻¹ ^ (1 / 2 : ℝ) *
      eLpNorm (F n - f) 2 (OrbitSurface.area Γ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul topMass (Or.inr hK)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
  rw [← originalPrimitive_sub]
  exact (originalPrimitivePullback_memLp_bound Γ c lo hi hc hwidth (F n - f)
    ((hF n).2.sub hf)).2

private theorem originalPrimitivePullback_cauchy
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (c : Classes.Primitive Γ) (lo hi : ℝ)
    (hc : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hwidth : ∀ r ∈ Icc lo hi, |r| < Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2)))
    (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 (OrbitSurface.area Γ))
    (F : ℕ → ActualPDE.Surface Γ → ℂ)
    (hF : ∀ n, ActualPDE.IsSmoothSquareIntegrable Γ (F n))
    (hMass : Tendsto (fun n => (hF n).2.toLp (F n)) atTop (𝓝 (hf.toLp f)))
    (hError : Tendsto (fun n => energy Γ hG (hf.toLp f - (hF n).2.toLp (F n))) atTop (𝓝 0)) :
    cylinderH1Cauchy lo hi (fun n => originalPrimitivePullback Γ c (F n)) := by
  let w := fun n => originalPrimitivePullback Γ c (F n)
  let μ := cylinderMeasure lo hi
  have hMassLocal := originalPrimitivePullback_L2_tendsto Γ c lo hi hc hwidth f hf F hF hMass
  have hMem (n : ℕ) : MemLp (w n) 2 μ :=
    continuous_memLp_modeCell lo hi _ (originalPrimitivePullback_C1 Γ c (F n) (hF n)).continuous
  have hMassCauchy : Tendsto (fun ij : ℕ × ℕ => eLpNorm (w ij.1 - w ij.2) 2 μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
    let hfLocal := (originalPrimitivePullback_memLp_bound Γ c lo hi hc hwidth f hf).1
    have hL : Tendsto (fun n => (hMem n).toLp (w n)) atTop
        (𝓝 (hfLocal.toLp (originalPrimitivePullback Γ c f))) :=
      tendsto_iff_edist_tendsto_0.mpr (by simpa only [Lp.edist_toLp_toLp] using hMassLocal)
    simpa only [Lp.edist_toLp_toLp, Function.comp_def, edist_self] using
      (hL.comp tendsto_fst).edist (hL.comp tendsto_snd)
  have hECauchy := WP.V5.Spectral.ActualFormAlgebra.actual_energy_difference_tendsto_zero Γ hG
    (fun n => (hF n).2.toLp (F n)) (hf.toLp f) hError
  have hDX : Tendsto
      (fun ij : ℕ × ℕ => eLpNorm (cylinderDX (w ij.1) - cylinderDX (w ij.2)) 2 μ)
      (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_zero_of_sq_le ENNReal.ofReal_ne_top hECauchy fun ij =>
      (originalPrimitive_derivative_differences_sq_le Γ hG c lo hi hc hwidth
        (F ij.1) (F ij.2) (hF ij.1) (hF ij.2)).1
  have hDY : Tendsto
      (fun ij : ℕ × ℕ => eLpNorm (cylinderDY (w ij.1) - cylinderDY (w ij.2)) 2 μ)
      (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_zero_of_sq_le ENNReal.ofReal_ne_top hECauchy fun ij =>
      (originalPrimitive_derivative_differences_sq_le Γ hG c lo hi hc hwidth
        (F ij.1) (F ij.2) (hF ij.1) (hF ij.2)).2
  have h1 : Tendsto (fun ij : ℕ × ℕ => cylinderH1Distance lo hi (w ij.1) (cylinderDX (w ij.1))
      (cylinderDY (w ij.1)) (w ij.2) (cylinderDX (w ij.2)) (cylinderDY (w ij.2)))
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [cylinderH1Distance, add_zero] using (hMassCauchy.add hDX).add hDY
  intro ε hε
  obtain ⟨pa, hpa, pb, hpb, h⟩ := eventually_prod_iff.mp
    (h1.eventually_lt_const (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨a, ha⟩ := eventually_atTop.mp hpa
  obtain ⟨b, hb⟩ := eventually_atTop.mp hpb
  exact ⟨max a b, fun m n hm hn => h (ha m ((le_max_left a b).trans hm))
    (hb n ((le_max_right a b).trans hn))⟩

private theorem periodic_eq_ae_on_strip {lo hi : ℝ} {f g : Plane → ℂ}
    (hf : cylinderPeriodic f) (hg : cylinderPeriodic g)
    (he : f =ᵐ[cylinderMeasure lo hi] g) :
    f =ᵐ[volume.restrict (openCylinder lo hi)] g := by
  rw [cylinderMeasure_eq_open_half] at he
  have hcell := (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ico)).mp he
  have htranslate (n : ℤ) : ∀ᵐ p : Plane ∂volume,
      p + (0, (n : ℝ)) ∈ Ioo lo hi ×ˢ Ico (0 : ℝ) 1 →
        f (p + (0, (n : ℝ))) = g (p + (0, (n : ℝ))) :=
    (measurePreserving_add_right (volume : Measure Plane) (0, (n : ℝ))).quasiMeasurePreserving.ae
      hcell
  have hall := ae_all_iff.mpr htranslate
  have hO : IsOpen (openCylinder lo hi) :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem hO.measurableSet] with p hp hm
  obtain ⟨r, θ⟩ := p
  have hmem : (r, θ) + (0, ((-Int.floor θ : ℤ) : ℝ)) ∈ Ioo lo hi ×ˢ Ico (0 : ℝ) 1 := by
    simpa only [Prod.mk_add_mk, add_zero, Int.cast_neg, sub_eq_add_neg, Int.fract] using
      (show (r, Int.fract θ) ∈ Ioo lo hi ×ˢ Ico (0 : ℝ) 1 from
        ⟨hm, Int.fract_nonneg _, Int.fract_lt_one _⟩)
  have hF : Function.Periodic (fun x : ℝ => f (r, x)) 1 := hf r
  have hG : Function.Periodic (fun x : ℝ => g (r, x)) 1 := hg r
  have hp' := hp (-Int.floor θ) hmem
  simp only [Prod.mk_add_mk, add_zero] at hp'
  have hf' : f (r, θ + ((-Int.floor θ : ℤ) : ℝ)) = f (r, θ) := by
    simpa only [mul_one] using hF.int_mul (-Int.floor θ) θ
  have hg' : g (r, θ + ((-Int.floor θ : ℤ) : ℝ)) = g (r, θ) := by
    simpa only [mul_one] using hG.int_mul (-Int.floor θ) θ
  exact hf'.symm.trans (hp'.trans hg')

theorem circle_mean_limit_of_strong_trace (w : ℕ → Plane → ℂ)
    (hs : smoothCylinderSequence w) (x : ℝ) (q : ℝ → ℂ) (hq : MemLp q 2 circleMeasure)
    (h : cylinderTraceConverges x w q) :
    Tendsto (fun n => ∫ θ, w n (x, θ) ∂circleMeasure)
      atTop (𝓝 (∫ θ, q θ ∂circleMeasure)) := by
  let : IsFiniteMeasure circleMeasure := by unfold circleMeasure; infer_instance
  have hmass : circleMeasure univ = 1 := by simp [circleMeasure]
  have hMem n : MemLp (fun θ => w n (x, θ)) 2 circleMeasure :=
    continuous_circle_memLp _ ((hs n).1.continuous.comp (continuous_const.prodMk continuous_id))
  have hbound n : ‖(∫ θ, w n (x, θ) ∂circleMeasure) - (∫ θ, q θ ∂circleMeasure)‖ ≤
      (eLpNorm (fun θ => w n (x, θ) - q θ) 2 circleMeasure).toReal := by
    let d := (fun θ => w n (x, θ)) - q
    have hd : MemLp d 2 circleMeasure := (hMem n).sub hq
    have hnorm : eLpNorm d 1 circleMeasure ≤ eLpNorm d 2 circleMeasure := by
      simpa only [hmass, ENNReal.one_rpow, mul_one] using
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
          hd.aestronglyMeasurable
    rw [← integral_sub ((hMem n).integrable (by norm_num)) (hq.integrable (by norm_num))]
    change ‖∫ θ, d θ ∂circleMeasure‖ ≤ (eLpNorm d 2 circleMeasure).toReal
    refine (norm_integral_le_lintegral_norm _).trans ?_
    rw [eLpNorm_one_eq_lintegral_enorm hd.aestronglyMeasurable] at hnorm
    exact ENNReal.toReal_mono hd.eLpNorm_ne_top (by simpa only [ofReal_norm] using hnorm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hr := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp h
  simp only [Function.comp_def, ENNReal.toReal_zero] at hr
  exact squeeze_zero (fun _ => norm_nonneg _) hbound hr

/-- One original ambient form approximation converges strongly on the same embedded
primitive Fermi cylinder. Its two angular means converge to the integrals of the
genuine weak traces of the original restriction. -/
theorem originalPrimitive_strong_H1_traces_of_form_approximation
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (c : Classes.Primitive Γ) (lo hi : ℝ)
    (hc : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c))) (hlt : lo < hi)
    (hwidth : ∀ r ∈ Icc lo hi, |r| < Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2)))
    (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 (OrbitSurface.area Γ))
    (F : ℕ → ActualPDE.Surface Γ → ℂ)
    (hF : ∀ n, ActualPDE.IsSmoothSquareIntegrable Γ (F n))
    (hMass : Tendsto (fun n => (hF n).2.toLp (F n)) atTop (𝓝 (hf.toLp f)))
    (hError : Tendsto (fun n => energy Γ hG (hf.toLp f - (hF n).2.toLp (F n))) atTop (𝓝 0)) :
    ∃ gx gy : Plane → ℂ, ∃ qL qR : ℝ → ℂ,
      hasCylinderH1Traces lo hi (originalPrimitivePullback Γ c f) gx gy qL qR ∧
      cylinderH1Converges lo hi (fun n => originalPrimitivePullback Γ c (F n))
        (originalPrimitivePullback Γ c f) gx gy ∧
      ∀ x q, (x = lo ∧ q = qL ∨ x = hi ∧ q = qR) →
        Tendsto (fun n => ∫ θ, originalPrimitivePullback Γ c (F n) (x, θ) ∂circleMeasure)
          atTop (𝓝 (∫ θ, q θ ∂circleMeasure)) := by
  let w := fun n => originalPrimitivePullback Γ c (F n)
  let u := originalPrimitivePullback Γ c f
  let μ := cylinderMeasure lo hi
  have hs : smoothCylinderSequence w := fun n =>
    ⟨originalPrimitivePullback_C1 Γ c (F n) (hF n),
      originalPrimitivePullback_periodic Γ c (F n)⟩
  have hcauchy := originalPrimitivePullback_cauchy Γ hG c lo hi hc hwidth f hf F hF hMass hError
  obtain ⟨v, gx, gy, qL, qR, hv, hH1, hL, hR⟩ :=
    ApprovedClassical.cylinder_h1_completion_gluing.1 lo hi hlt w hs hcauchy
  rcases hv with ⟨hweak, hpv, hpx, hpy, hmV, hmX, hmY, hmL, hmR, _⟩
  have hmU : MemLp u 2 μ := (originalPrimitivePullback_memLp_bound Γ c lo hi hc hwidth f hf).1
  have hmW (n : ℕ) : MemLp (w n) 2 μ := continuous_memLp_modeCell lo hi _ (hs n).1.continuous
  have hV0 : Tendsto (fun n => eLpNorm (w n - v) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hH1
      (Eventually.of_forall fun _ => bot_le)
      (Eventually.of_forall fun _ => le_trans (le_add_right le_rfl) (le_add_right le_rfl))
  have hU0 := originalPrimitivePullback_L2_tendsto Γ c lo hi hc hwidth f hf F hF hMass
  have hV : Tendsto (fun n => (hmW n).toLp (w n)) atTop (𝓝 (hmV.toLp v)) :=
    tendsto_iff_edist_tendsto_0.mpr (by simpa only [Lp.edist_toLp_toLp] using hV0)
  have hU : Tendsto (fun n => (hmW n).toLp (w n)) atTop (𝓝 (hmU.toLp u)) :=
    tendsto_iff_edist_tendsto_0.mpr (by simpa only [Lp.edist_toLp_toLp] using hU0)
  have hLpEq := congrArg (fun g : Lp ℂ 2 μ => (g : Plane → ℂ)) (tendsto_nhds_unique hV hU)
  have he : v =ᵐ[μ] u := ((MemLp.coeFn_toLp hmV).symm.trans
    (EventuallyEq.of_eq hLpEq)).trans (MemLp.coeFn_toLp hmU)
  have hpU : cylinderPeriodic u := originalPrimitivePullback_periodic Γ c f
  have huWeak := weakGradientOn_congr_ae hweak (periodic_eq_ae_on_strip hpv hpU he)
  have hH1U : cylinderH1Converges lo hi w u gx gy := by
    unfold cylinderH1Converges cylinderH1Distance at hH1 ⊢
    have he' (n : ℕ) : eLpNorm (w n - v) 2 μ = eLpNorm (w n - u) 2 μ :=
      eLpNorm_congr_ae (he.mono fun _ hp => by simp [hp])
    convert hH1 using 1
    funext n
    rw [he']
  refine ⟨gx, gy, qL, qR, ⟨huWeak, hpU, hpx, hpy, hmU, hmX, hmY, hmL, hmR,
    w, hs, hH1U, hL, hR⟩, hH1U, ?_⟩
  rintro x q (⟨hx, hq⟩ | ⟨hx, hq⟩) <;> rw [hx, hq]
  · exact circle_mean_limit_of_strong_trace w hs lo qL hmL hL
  · exact circle_mean_limit_of_strong_trace w hs hi qR hmR hR

end WP.V5.Stage1.FermiCollar
