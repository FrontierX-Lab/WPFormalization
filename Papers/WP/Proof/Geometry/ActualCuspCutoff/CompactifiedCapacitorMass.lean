import Papers.WP.Proof.Geometry.ActualFilledCuspMeasure.Bound
import Papers.WP.Proof.Geometry.ActualFilledCuspMeasure.Filled
import Papers.WP.Proof.Geometry.ActualCuspArea

/-! The area of arbitrarily shallow conformal caps approaches the full
original area from below, on the actual compactification. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Spectral.FilledCuspMeasure

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.UniformCusps
open WP.V5.Task2.CriticalMoving
open WP.V5.Local.ConformalWitness.CuspDiskFamily

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance cappedMassDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance cappedMassFree : IsCancelSMul C.lift.group ℍ := C.free
local instance cappedMassMeasurable : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance cappedMassBorel : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- All removed mass, including the correct Jacobi factor for each cusp. -/
theorem original_total_capped_tail_area (e : ℝ) (he : 0 < e) (hes : e ≤ 1/4) :
    OrbitSurface.area C.lift.group (uniformCore C e he)ᶜ =
      (C.atlas.count : ℝ≥0∞) * ENNReal.ofReal (2 * Real.sinh e) := by
  rw [← Measure.restrict_apply_univ, ← source_cusp_sum_measure C e he hes,
    Measure.finsetSum_apply]
  have each (j : Fin C.atlas.count) :
      OrbitSurface.area C.lift.group (cuspRegion C.lift.group e (C.atlas.generator j)) =
        ENNReal.ofReal (2 * Real.sinh e) :=
    area_projected_parabolic_horoball C.lift.group (C.atlas.generator j)
      (generator_primitive C j).1 (generator_abs_trace C j)
      (generator_primitive C j).2 e he hes
  simp only [Measure.restrict_apply_univ, each, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- One can retain at least half the original area with the capped measure.
The conclusion compares measures and masses on the same original quotient
and its canonical filled compactification. -/
theorem exists_filled_measure_retain_half
    (hpos : 0 < OrbitSurface.area C.lift.group univ)
    (hfin : OrbitSurface.area C.lift.group univ ≠ ⊤) :
    ∃ (e : ℝ) (he : 0 < e), e ≤ 1/4 ∧
      regularizedMeasure C e he ≤ OrbitSurface.area C.lift.group ∧
      OrbitSurface.area C.lift.group univ / 2 ≤ filledMeasure C e he univ := by
  let μ := OrbitSurface.area C.lift.group
  let a := (μ univ).toReal
  have ha : 0 < a := ENNReal.toReal_pos hpos.ne' hfin
  let m := C.atlas.count
  have hg : ContinuousAt (fun e : ℝ => (m : ℝ) * (2 * Real.sinh e)) 0 := by
    fun_prop
  obtain ⟨d,hd,hnear⟩ := (Metric.continuousAt_iff.mp hg) (a/2) (by positivity)
  let e := min (d/2) (1/4)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have hes : e ≤ 1/4 := min_le_right _ _
  have hed : e < d := (min_le_left _ _).trans_lt (by linarith)
  have ht := hnear (x := e) (by simpa [Real.dist_eq,abs_of_pos he] using hed)
  have hsmall : (m : ℝ) * (2 * Real.sinh e) ≤ a/2 := by
    simpa only [Real.dist_eq,Real.sinh_zero,mul_zero,sub_zero,
      abs_of_nonneg (show 0 ≤ (m : ℝ) * (2 * Real.sinh e) from
        mul_nonneg (Nat.cast_nonneg _) (by positivity [Real.sinh_pos_iff.mpr he]))] using ht.le
  have htail : μ (uniformCore C e he)ᶜ ≤ μ univ / 2 := by
    rw [original_total_capped_tail_area C e he hes, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg _)]
    change ENNReal.ofReal ((m : ℝ) * (2 * Real.sinh e)) ≤ μ univ / 2
    have hden : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    rw [← hden, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
    exact ENNReal.ofReal_le_ofReal hsmall
  have hcore : μ univ / 2 ≤ μ (uniformCore C e he) := by
    let K := uniformCore C e he
    have hK : μ K ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
    have hT : μ Kᶜ ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
    have hadd := measure_add_measure_compl (μ := μ) (uniform_core_closed C e he).measurableSet
    have hsum := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add hK hT] at hsum
    have hdiv : μ univ / 2 ≠ ⊤ := by finiteness
    have ht' := (ENNReal.toReal_le_toReal hT hdiv).mpr htail
    rw [ENNReal.toReal_div] at ht'
    norm_num at ht'
    apply (ENNReal.toReal_le_toReal hdiv hK).mp
    rw [ENNReal.toReal_div]
    norm_num
    linarith
  refine ⟨e,he,hes,regularizedMeasure_le_original C e he hes,?_⟩
  have hc := core_measure_le_regularized C e he (s := univ)
  rw [Measure.restrict_apply_univ] at hc
  rw [filledMeasure,Measure.map_apply
    (continuous_oldPoint C.lift.group).measurable
    MeasurableSet.univ, preimage_univ]
  exact hcore.trans hc

end WP.V5.Spectral.FilledCuspMeasure
