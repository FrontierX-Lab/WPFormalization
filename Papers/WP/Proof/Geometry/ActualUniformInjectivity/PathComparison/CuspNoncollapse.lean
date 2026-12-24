import Papers.WP.Proof.Geometry.ActualUniformInjectivity.PathComparison.Area

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.UniformInjectivity
open WP.V5.Geometry.ConformalNormal Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- Uniform actual noncollapse on the ENTIRE original closed depth-d
cusp and its added center. The radius and area precede ALL source groups,
cusps and points; the real original closed-tail/disk identity supplies
membership. No restriction to nonnegative physical u is made. -/
theorem whole_cusp_intrinsic_noncollapse (d : ℝ) (hd : 0<d) (hdfill : d<fillCut) :
    ∃r v : ℝ, 0<r ∧ 0<v ∧
      ∀(Gamma : SurfaceGroup)(n : ℕ)(C : LabelledCuspGeometry Gamma n),
        letI : DiscreteTopology C.lift.group := C.discrete
        letI : IsCancelSMul C.lift.group ℍ := C.free
        letI : MeasurableSpace (FilledPoint C.lift.group) := borel _
        ∀(c : ParabolicCuspClass C.lift.group)(p : FilledPoint C.lift.group),
          p∈oldPoint C.lift.group '' closure (cuspClassRegionAt C.lift.group d c) ∪
            {newPoint C.lift.group c} →
          ENNReal.ofReal v≤areaMeasure (actualWeight C)
            {q | intrinsicEDist (actualWeight C) p q<ENNReal.ofReal r} := by
  obtain ⟨m,M,hm,hM,hall⟩ := actual_cusp_intrinsic_ball_area
  let R := cuspDiskRadius d
  have hR : R<fillRadius := cuspDiskRadius_strictMono hd hdfill
  obtain ⟨eta,heta,hwin⟩ := hall R hR
  refine ⟨Real.sqrt M*eta,m*(eta^2*Real.pi),mul_pos (Real.sqrt_pos.mpr hM) heta,
    mul_pos hm (mul_pos (sq_pos_of_pos heta) Real.pi_pos),?_⟩
  intro Gamma n C
  have : DiscreteTopology C.lift.group := C.discrete
  have : IsCancelSMul C.lift.group ℍ := C.free
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  intro c p hp
  rw [←range_closedCenterDisk_at_depth C.lift.group c d hd hdfill] at hp
  obtain ⟨z,hz⟩ := hp
  have hz0 : ‖z.val‖≤R := z.property
  have hpoint : (chartAt ℂ (newPoint C.lift.group c)).symm z.val=p := by
    change (centerFilledChart C.lift.group c).symm z.val=p
    rw [centerFilledChart_symm_apply C.lift.group c z.val (hz0.trans_lt hR)]
    exact hz
  have hw := hwin Gamma n C c z.val hz0
  rw [hpoint] at hw
  apply le_trans (le_of_eq ?_) hw
  rw [Complex.volume_ball]
  rw [ENNReal.ofReal_mul hm.le,ENNReal.ofReal_mul (sq_nonneg eta),ENNReal.ofReal_pow heta.le]
  rw [←NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]
/-- The same whole-cusp bound holds at EVERY smaller coordinate scale.
This permits one common curvature-comparison radius, rather than using
an area bound only at one possibly too large radius. -/
theorem whole_cusp_all_small_scales (d : ℝ) (hd : 0<d) (hdfill : d<fillCut) :
    ∃m M eta : ℝ, 0 < m ∧ 0 < M ∧ 0 < eta ∧
      ∀s : ℝ, 0 < s → s≤eta →
      ∀(Gamma : SurfaceGroup)(n : ℕ)(C : LabelledCuspGeometry Gamma n),
        letI : DiscreteTopology C.lift.group := C.discrete
        letI : IsCancelSMul C.lift.group ℍ := C.free
        letI : MeasurableSpace (FilledPoint C.lift.group) := borel _
        ∀(c : ParabolicCuspClass C.lift.group)(p : FilledPoint C.lift.group),
          p∈oldPoint C.lift.group '' closure (cuspClassRegionAt C.lift.group d c) ∪
            {newPoint C.lift.group c} →
          ENNReal.ofReal (m*(s^2*Real.pi))≤areaMeasure (actualWeight C)
            {q | intrinsicEDist (actualWeight C) p q<ENNReal.ofReal (Real.sqrt M*s)} := by
  obtain ⟨m,M,hm,hM,hall⟩ := actual_cusp_stock_windows
  let R := cuspDiskRadius d
  have hR : R<fillRadius := cuspDiskRadius_strictMono hd hdfill
  obtain ⟨eta,heta,hwin⟩ := hall R hR
  refine ⟨m,M,eta,hm,hM,heta,?_⟩
  intro s hs hse Gamma n C
  have : DiscreteTopology C.lift.group := C.discrete
  have : IsCancelSMul C.lift.group ℍ := C.free
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  let : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩
  intro c p hp
  rw [←range_closedCenterDisk_at_depth C.lift.group c d hd hdfill] at hp
  obtain ⟨z,hz⟩ := hp
  have hz0 : ‖z.val‖≤R := z.property
  have hpoint : (chartAt ℂ (newPoint C.lift.group c)).symm z.val=p := by
    change (centerFilledChart C.lift.group c).symm z.val=p
    rw [centerFilledChart_symm_apply C.lift.group c z.val (hz0.trans_lt hR)]
    exact hz
  have hD : ∀w : ℂ, ‖w-z.val‖≤ s → w∈(chartAt ℂ (newPoint C.lift.group c)).target :=
    fun w hw => (hwin Gamma n C c z.val w hz0 (hw.trans hse)).1
  have hmu : ∀w : ℂ, ‖w-z.val‖≤ s → pointCoefficient C (newPoint C.lift.group c) w≤M :=
    fun w hw => (hwin Gamma n C c z.val w hz0 (hw.trans hse)).2.2
  have hml : ∀w∈ball z.val s, m ≤pointCoefficient C (newPoint C.lift.group c) w := by
    intro w hw
    have hn : ‖w-z.val‖ ≤ s := by
      simpa only [dist_eq_norm] using (show dist w z.val<s from hw).le
    exact (hwin Gamma n C c z.val w hz0 (hn.trans hse)).2.1
  have harea := (preferred_disk_area_lower C (newPoint C.lift.group c) z.val s m
    (fun w hw => hD w (by simpa only [dist_eq_norm] using (show dist w z.val<s from hw).le)) hml).trans
      (measure_mono (original_chart_disk_in_intrinsic_ball C (newPoint C.lift.group c) z.val s M hs hM hD hmu))
  rw [hpoint] at harea
  apply le_trans (le_of_eq ?_) harea
  rw [Complex.volume_ball,ENNReal.ofReal_mul hm.le,ENNReal.ofReal_mul (sq_nonneg s),
    ENNReal.ofReal_pow hs.le,←NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]
end WP.V5.Spectral.UniformInjectivityPath
