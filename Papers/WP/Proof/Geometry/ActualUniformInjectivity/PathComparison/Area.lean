import Papers.WP.Proof.Geometry.ActualUniformInjectivity.PathComparison.Balls
import Papers.WP.Proof.Geometry.ActualFilledWeightArea.Whole
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.UniformInjectivity
open WP.V5.Geometry.ConformalNormal Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- Reuse of the original all-old/all-center area graphs on EVERY
preferred chart; the actual derived-area identity is not assumed anew. -/
lemma preferred_area_map (p : FilledPoint C.lift.group) :
    Measure.map (chartAt ℂ p).symm
      (((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (pointCoefficient C p z))).restrict
        (chartAt ℂ p).target) =
      (areaMeasure (actualWeight C)).restrict (chartAt ℂ p).source := by
  rw [actual_weight_area_eq_modified_measure C]
  cases p with
  | inl q => exact (original_old_filled_chart_measurePreserving C q).map_eq
  | inr c =>
    let j := (sourceCuspEquiv C).symm c
    have hj : sourceCuspEquiv C j=c := (sourceCuspEquiv C).apply_symm_apply c
    have h := original_center_filled_chart_map C j
    rw [hj] at h
    exact h

/-- True local area of the actual preferred-chart disk. No global
measurability of a partial-homeomorphism outside its domain is presumed. -/
theorem preferred_disk_area (p : FilledPoint C.lift.group) (z0 : ℂ) (r : ℝ)
    (hD : ball z0 r ⊆ (chartAt ℂ p).target) :
    areaMeasure (actualWeight C) ((chartAt ℂ p).symm '' ball z0 r) =
      ∫⁻z in ball z0 r, ENNReal.ofReal (pointCoefficient C p z) := by
  let e := chartAt ℂ p
  let S := ball z0 r
  let T := e.symm '' S
  have hop : IsOpen T := e.isOpen_image_symm_of_subset_target isOpen_ball hD
  have hsub : T ⊆ e.source := by
    rintro q ⟨z,hz,rfl⟩
    exact e.map_target (hD hz)
  have hpre : e.symm ⁻¹' T ∩ e.target=S := by
    ext z
    constructor
    · rintro ⟨⟨w,hw,heq⟩,hz⟩
      have he : w=z := e.symm.injOn (hD hw) hz heq
      simpa only [he] using hw
    · intro hz
      exact ⟨⟨z,hz,rfl⟩,hD hz⟩
  have ha : AEMeasurable e.symm
      (((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (pointCoefficient C p z))).restrict e.target) :=
    e.continuousOn_symm.aemeasurable e.open_target.measurableSet
  have hh := congrArg (fun mu : Measure (FilledPoint C.lift.group) => mu T) (preferred_area_map C p)
  rw [Measure.map_apply_of_aemeasurable ha hop.measurableSet,
    Measure.restrict_apply' e.open_target.measurableSet,
    Measure.restrict_apply' e.open_source.measurableSet,hpre,inter_eq_self_of_subset_left hsub] at hh
  rw [←hh]
  exact withDensity_apply _ isOpen_ball.measurableSet

/-- A lower coordinate tensor bound produces a REAL area lower bound
on the same geometric image, with the original Euclidean normalization. -/
theorem preferred_disk_area_lower (p : FilledPoint C.lift.group) (z0 : ℂ) (r m : ℝ)
    (hD : ball z0 r ⊆ (chartAt ℂ p).target)
    (hm : ∀z∈ball z0 r, m ≤ pointCoefficient C p z) :
    ENNReal.ofReal m*volume (ball z0 r) ≤
      areaMeasure (actualWeight C) ((chartAt ℂ p).symm '' ball z0 r) := by
  rw [preferred_disk_area C p z0 r hD]
  calc
    _ = ∫⁻_z in ball z0 r, ENNReal.ofReal m := by simp only [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ _ := setLIntegral_mono' isOpen_ball.measurableSet (fun z hz => ENNReal.ofReal_le_ofReal (hm z hz))

/-- Genuine same-source cusp-region noncollapse for the original new
path balls. ONE tensor window supplies BOTH its distance and area graph. -/
theorem actual_cusp_intrinsic_ball_area : ∃m M : ℝ, 0 < m ∧ 0 < M ∧
    ∀R : ℝ, R < fillRadius → ∃eta : ℝ, 0 < eta ∧
      ∀(Gamma : SurfaceGroup)(n : ℕ)(C : LabelledCuspGeometry Gamma n),
        letI : DiscreteTopology C.lift.group := C.discrete
        letI : IsCancelSMul C.lift.group ℍ := C.free
        letI : MeasurableSpace (FilledPoint C.lift.group) := borel _
        ∀(c : ParabolicCuspClass C.lift.group)(z0 : ℂ), ‖z0‖ ≤ R →
          ENNReal.ofReal m*volume (ball z0 eta) ≤
            areaMeasure (actualWeight C)
              {q | intrinsicEDist (actualWeight C)
                ((chartAt ℂ (newPoint C.lift.group c)).symm z0) q < ENNReal.ofReal (Real.sqrt M*eta)} := by
  obtain ⟨m,M,hm,hM,hall⟩ := actual_cusp_stock_windows
  refine ⟨m,M,hm,hM,?_⟩
  intro R hR
  obtain ⟨eta,heta,hwin⟩ := hall R hR
  refine ⟨eta,heta,?_⟩
  intro Gamma n C
  have : DiscreteTopology C.lift.group := C.discrete
  have : IsCancelSMul C.lift.group ℍ := C.free
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  let : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩
  intro c z0 hz0
  have hD : ball z0 eta ⊆ (chartAt ℂ (newPoint C.lift.group c)).target := by
    intro z hz
    exact (hwin Gamma n C c z0 z hz0
      (by simpa only [dist_eq_norm] using (show dist z z0 < eta from hz).le)).1
  apply (preferred_disk_area_lower C (newPoint C.lift.group c) z0 eta m hD ?_).trans
    (measure_mono (original_chart_disk_in_intrinsic_ball C (newPoint C.lift.group c) z0 eta M heta hM ?_ ?_))
  · intro z hz
    exact (hwin Gamma n C c z0 z hz0
      (by simpa only [dist_eq_norm] using (show dist z z0 < eta from hz).le)).2.1
  · intro z hz
    exact (hwin Gamma n C c z0 z hz0 hz).1
  · intro z hz
    exact (hwin Gamma n C c z0 z hz0 hz).2.2
end WP.V5.Spectral.UniformInjectivityPath
