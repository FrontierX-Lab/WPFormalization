import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SphericalAverage
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! A measure-level original polar change of variables, allowing
integrable functions with a singularity at the pole. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal CompactlySupported
open WP.V5.Local.Representation WP.V5.AmbientSpectral
open WP.Geometry.HyperbolicModel.Axial

namespace WP.V5.Spectral.SchulzeExact

/-- The actual circumference factor of hyperbolic polar coordinates. -/
def actualPolarDensity (r : ℝ) : ℝ := 2 * Real.pi * Real.sinh r

/-- The physical radial measure before the original probability angle. -/
def actualPolarRadialMeasure (T : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 T)).withDensity (fun r => ENNReal.ofReal (actualPolarDensity r))

/-- Actual original angular and radial coordinates around the base point. -/
def actualPolarPointI (p : ℝ × ℝ) : ℍ :=
  rotation p.2 • axis p.1

private theorem continuous_actualPolarPointI : Continuous actualPolarPointI :=
  (continuous_rotation.comp continuous_snd).smul (isometry_axis.continuous.comp continuous_fst)

private theorem actualPolarDensity_continuous : Continuous actualPolarDensity :=
  continuous_const.mul Real.continuous_sinh

private theorem actualPolarRadialMeasure_finite (T : ℝ) :
    IsFiniteMeasure (actualPolarRadialMeasure T) := by
  have h : IntegrableOn actualPolarDensity (Ioc (0 : ℝ) T) :=
    (actualPolarDensity_continuous.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  exact isFiniteMeasure_withDensity_ofReal h.hasFiniteIntegral

set_option maxHeartbeats 400000 in
/-- Equality of the genuine hyperbolic ball measure and the frame-polar
pushforward, without any regularity requirement on an integrand. -/
theorem actual_polar_ball_I_measure (T : ℝ) (hT : 0 ≤ T) :
    Measure.map actualPolarPointI ((actualPolarRadialMeasure T).prod rotationAngleLaw) =
      (volume : Measure ℍ).restrict (ball UpperHalfPlane.I T) := by
  let radialMeasure := actualPolarRadialMeasure T
  let polarMeasure := radialMeasure.prod rotationAngleLaw
  let m : Measure ℍ := Measure.map actualPolarPointI polarMeasure
  let b : Measure ℍ := volume.restrict (ball UpperHalfPlane.I T)
  letI : IsProbabilityMeasure rotationAngleLaw := rotationAngleLaw_isProbability
  letI : IsFiniteMeasure radialMeasure := actualPolarRadialMeasure_finite T
  letI : IsFiniteMeasure m := by dsimp only [m]; infer_instance
  letI : IsFiniteMeasure b := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall UpperHalfPlane.I T).measure_lt_top⟩
  change m = b
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hF : Integrable (fun z : ℍ => f z) m := f.integrable
  have hFP : Integrable (fun p : ℝ × ℝ => f (actualPolarPointI p)) polarMeasure :=
    hF.comp_measurable continuous_actualPolarPointI.measurable
  have hBase := integral_ball_I_eq_frame_polar f.continuous hT
  rw [intervalIntegral.integral_of_le hT] at hBase
  have hD : Measurable (fun r => (actualPolarDensity r).toNNReal) :=
    (continuous_real_toNNReal.comp actualPolarDensity_continuous).measurable
  have hDensity r : ENNReal.ofReal (actualPolarDensity r) =
      ((actualPolarDensity r).toNNReal : ℝ≥0∞) := rfl
  calc
    _ = ∫ p, f (actualPolarPointI p) ∂polarMeasure :=
      integral_map continuous_actualPolarPointI.measurable.aemeasurable f.continuous.aestronglyMeasurable
    _ = ∫ r, ∫ θ, f (rotation θ • axis r) ∂rotationAngleLaw ∂radialMeasure :=
      integral_prod _ hFP
    _ = ∫ r in Ioc (0 : ℝ) T,
        (actualPolarDensity r).toNNReal • ∫ θ, f (rotation θ • axis r) ∂rotationAngleLaw := by
      change (∫ r, (∫ θ, f (rotation θ • axis r) ∂rotationAngleLaw) ∂radialMeasure) = _
      simp only [radialMeasure,actualPolarRadialMeasure,hDensity]
      exact integral_withDensity_eq_integral_smul hD _
    _ = ∫ r in Ioc (0 : ℝ) T,
        actualPolarDensity r • ∫ θ, f (rotation θ • axis r) ∂rotationAngleLaw := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr₀ : 0 ≤ r := (mem_Ioc.mp hr).1.le
      have hρ : 0 ≤ actualPolarDensity r :=
        mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr hr₀)
      simp only [NNReal.smul_def,Real.coe_toNNReal _ hρ]
    _ = _ := hBase.symm

/-- Exact polar integration of any integrable complex Green row on a
physical ball. Borel measurability is required only modulo its measure. -/
theorem actual_polar_ball_I_integrable (T : ℝ) (hT : 0 ≤ T) (F : ℍ → ℂ)
    (hF : IntegrableOn F (ball UpperHalfPlane.I T)) :
    (∫ z in ball UpperHalfPlane.I T, F z) =
      ∫ r, ∫ θ, F (rotation θ • axis r) ∂rotationAngleLaw ∂actualPolarRadialMeasure T := by
  let polarMeasure := (actualPolarRadialMeasure T).prod rotationAngleLaw
  let b : Measure ℍ := volume.restrict (ball UpperHalfPlane.I T)
  have hMap : Measure.map actualPolarPointI polarMeasure = b := actual_polar_ball_I_measure T hT
  have hMapF : Integrable F (Measure.map actualPolarPointI polarMeasure) := hMap.symm ▸ hF
  letI : IsProbabilityMeasure rotationAngleLaw := rotationAngleLaw_isProbability
  letI : IsFiniteMeasure (actualPolarRadialMeasure T) := actualPolarRadialMeasure_finite T
  have hFP := hMapF.comp_measurable continuous_actualPolarPointI.measurable
  change (∫ z, F z ∂b) = _
  rw [← hMap, integral_map continuous_actualPolarPointI.measurable.aemeasurable hMapF.aestronglyMeasurable]
  exact integral_prod _ hFP

end WP.V5.Spectral.SchulzeExact

namespace WP.V5.Spectral.SchulzeExact

/-- The physical polar radial measure on the open whole ray. -/
def actualPolarGlobalRadialMeasure : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun r => ENNReal.ofReal (actualPolarDensity r))

instance : IsLocallyFiniteMeasure actualPolarGlobalRadialMeasure :=
  IsLocallyFiniteMeasure.withDensity_ofReal actualPolarDensity_continuous

private theorem dist_actualPolarPointI (r θ : ℝ) :
    dist UpperHalfPlane.I (actualPolarPointI (r, θ)) = |r| := by
  have hA : axis 0 = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext_re_im <;> simp [UpperHalfPlane.I_re, UpperHalfPlane.I_im]
  calc
    _ = dist (rotation θ • axis 0) (rotation θ • axis r) := by
      change dist UpperHalfPlane.I (rotation θ • axis r) = _
      rw [hA,rotation_smul_I]
    _ = dist (axis 0) (axis r) := (isometry_smul ℍ (rotation θ)).dist_eq _ _
    _ = dist (0 : ℝ) r := isometry_axis.dist_eq _ _
    _ = _ := by simp [Real.dist_eq,abs_neg]

private theorem restrict_actualPolarGlobalRadialMeasure (T : ℝ) (hT : 0 < T) :
    actualPolarGlobalRadialMeasure.restrict (Ioo (-T) T) = actualPolarRadialMeasure T := by
  have hS : Ioo (-T) T ∩ Ioi (0 : ℝ) = Ioo 0 T := by
    ext r
    simp only [mem_inter_iff,mem_Ioo,mem_Ioi]
    constructor
    · rintro ⟨⟨_,hr⟩,hp⟩
      exact ⟨hp,hr⟩
    · rintro ⟨hp,hr⟩
      exact ⟨⟨(neg_lt_zero.mpr hT).trans hp,hr⟩,hp⟩
  rw [actualPolarGlobalRadialMeasure,actualPolarRadialMeasure,
    MeasureTheory.restrict_withDensity measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
    hS,restrict_Ioo_eq_restrict_Ioc]

/-- The full physical upstairs measure is the pushforward of the true
radial measure times the native probability angle. -/
theorem actual_polar_plane_I_measure :
    Measure.map actualPolarPointI (actualPolarGlobalRadialMeasure.prod rotationAngleLaw) =
      (volume : Measure ℍ) := by
  letI : IsProbabilityMeasure rotationAngleLaw := rotationAngleLaw_isProbability
  let polarMeasure := actualPolarGlobalRadialMeasure.prod rotationAngleLaw
  let m := Measure.map actualPolarPointI polarMeasure
  let B (n : ℕ) := ball UpperHalfPlane.I ((n : ℝ) + 1)
  have hCover : (⋃ n, B n) = univ := by
    ext z
    simp only [mem_iUnion,mem_univ,iff_true,B]
    obtain ⟨n,hn⟩ := exists_nat_gt (dist z UpperHalfPlane.I)
    exact ⟨n,mem_ball.mpr (hn.trans (by linarith))⟩
  have hMono : Monotone B := fun i j hij => ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hRes (n : ℕ) : m.restrict (B n) = (volume : Measure ℍ).restrict (B n) := by
    let T := (n : ℝ) + 1
    have hT : 0 < T := by positivity
    have hPre : actualPolarPointI ⁻¹' ball UpperHalfPlane.I T = Ioo (-T) T ×ˢ univ := by
      ext ⟨r,θ⟩
      rw [mem_preimage,mem_ball,dist_comm,dist_actualPolarPointI]
      simpa only [mem_prod,mem_univ,and_true,mem_Ioo] using (abs_lt (a := r) (b := T))
    change (Measure.map actualPolarPointI polarMeasure).restrict (ball UpperHalfPlane.I T) = _
    rw [Measure.restrict_map continuous_actualPolarPointI.measurable measurableSet_ball,hPre]
    rw [← Measure.restrict_prod_eq_prod_univ,restrict_actualPolarGlobalRadialMeasure T hT]
    exact actual_polar_ball_I_measure T hT.le
  change m = volume
  ext s hs
  calc
    m s = ⨆ n, m.restrict (B n) s := by
      rw [← Measure.restrict_iUnion_apply_eq_iSup hMono.directed_le hs,hCover,Measure.restrict_univ]
    _ = ⨆ n, (volume : Measure ℍ).restrict (B n) s := by simp only [hRes]
    _ = volume s := by
      rw [← Measure.restrict_iUnion_apply_eq_iSup hMono.directed_le hs,hCover,Measure.restrict_univ]

/-- The full global measure formula with the native frame rooted at
the given physical point. -/
theorem actual_polar_plane_measure (z : ℍ) :
    Measure.map (fun p : ℝ × ℝ => modelFrame (z,p.2) • axis p.1)
      (actualPolarGlobalRadialMeasure.prod rotationAngleLaw) = (volume : Measure ℍ) := by
  let a := UpperHalfPlane.toSL2R z
  have hMP : MeasurePreserving (fun y : ℍ => a • y) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ a) volume
  have hF (p : ℝ × ℝ) : modelFrame (z,p.2) • axis p.1 = a • actualPolarPointI p := by
    simp only [modelFrame,mul_smul,mk_smul,actualPolarPointI,a]
  simp_rw [hF]
  change Measure.map ((fun y : ℍ => a • y) ∘ actualPolarPointI) _ = _
  rw [← Measure.map_map hMP.measurable continuous_actualPolarPointI.measurable,
    actual_polar_plane_I_measure,hMP.map_eq]

end WP.V5.Spectral.SchulzeExact
