import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourLabelErrorBorel
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourHeight

/-! The observed height and actual labels used in the probability
extraction of the physical proxy. Recording a clipped real error makes
this a Polish-space observation without changing the vanishing criterion. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
open Set Filter MeasureTheory
open scoped Topology ENNReal unitInterval

namespace WP.V5.Brownian.BC

open Common WPQStarClassCoupling

abbrev OrdinaryContourCodingObservation := C(I,ℝ) × C(I,ℝ) × ℝ

abbrev contourIntervalInclusion : C(I,ℝ) :=
  ⟨Subtype.val,continuous_subtype_val⟩

/-- Height, continuous labels, and the truncated label interpolation
error on the same original finite contour. -/
def actualOrdinaryContourCodingObservation (n : ℕ) (t : StrictFiniteTree 0) :
    OrdinaryContourCodingObservation :=
  (finiteNormalizedContourHeight t.val,
    continuousActualOrdinaryLabelPath n t,
    (min 1 (actualOrdinaryLabelInterpolationError n t)).toReal)

theorem measurable_actualOrdinaryContourCodingObservation (n : ℕ) :
    @Measurable (StrictFiniteTree 0) OrdinaryContourCodingObservation inferInstance
      (borel C(I,ℝ) |>.prod (borel C(I,ℝ) |>.prod inferInstance))
      (actualOrdinaryContourCodingObservation n) := by
  let : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
  let : BorelSpace C(I,ℝ) := ⟨rfl⟩
  exact (measurable_finiteNormalizedContourHeight.comp measurable_subtype_coe).prodMk
    ((measurable_continuousActualOrdinaryLabelPath n).prodMk
      (ENNReal.measurable_toReal.comp (measurable_const.min
        (measurable_actualOrdinaryLabelInterpolationError n))))

/-- Exact reverse transfer from a convergent coding observation with
zero error to convergence of the original noninterpolated labels. -/
theorem actual_ordinary_label_uniform_of_coding_observations
    (size : ℕ → ℕ) (tree : ℕ → StrictFiniteTree 0)
    (H Z : C(I,ℝ))
    (h : Tendsto (fun n => actualOrdinaryContourCodingObservation (size n) (tree n))
      atTop (𝓝 (H,Z,0))) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |((size n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n) s-Z s| < ε := by
  have hZ : Tendsto (fun n => continuousActualOrdinaryLabelPath (size n) (tree n))
      atTop (𝓝 Z) := (continuousAt_fst.comp continuousAt_snd).tendsto.comp h
  have hErr : Tendsto (fun n =>
      (min 1 (actualOrdinaryLabelInterpolationError (size n) (tree n))).toReal)
      atTop (𝓝 (0:ℝ)) := (continuousAt_snd.comp continuousAt_snd).tendsto.comp h
  intro ε hε
  let δ := min (ε/2) 1
  have hδ : 0 < δ := lt_min (half_pos hε) zero_lt_one
  have hδ₀ : δ ≤ ε/2 := min_le_left _ _
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  filter_upwards [hErr.eventually (Iio_mem_nhds hδ),eventually_atTop.mpr (Metric.tendsto_atTop.mp hZ δ hδ)] with n h₁ h₂
  let e := actualOrdinaryLabelInterpolationError (size n) (tree n)
  have he : (min 1 e).toReal < δ := h₁
  have hMin : min 1 e ≤ ENNReal.ofReal δ :=
    (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
      ENNReal.ofReal_ne_top).mp (by rw [ENNReal.toReal_ofReal hδ.le]; exact he.le)
  have hLt : e < 1 := by
    by_contra! he'
    rw [min_eq_left he',ENNReal.toReal_one] at he
    exact he.not_ge hδ₁
  rw [min_eq_right hLt.le] at hMin
  have hRaw := (actual_ordinary_label_interpolation_error_le_iff _ _ δ hδ.le).mp hMin
  intro s
  let z := ((size n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n) s
  let g := continuousActualOrdinaryLabelPath (size n) (tree n)
  have hPL : |g s-Z s| ≤ dist g Z := by
    simpa only [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist (f:=g) (g:=Z) s)
  have hP : |g s-Z s| < δ := hPL.trans_lt h₂
  have hG : |z-g s| ≤ δ := by rw [abs_sub_comm]; exact hRaw s
  have hTri := abs_sub_le z (g s) (Z s)
  change |z-Z s| < ε
  linarith only [hP,hG,hTri,hδ₀]

/-- A uniform raw BC label coupling automatically supplies the present
continuous coding observations and the zero limiting error coordinate. -/
theorem actual_ordinary_coding_observations_tendsto
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop)
    (tree : ℕ → StrictFiniteTree 0) (hTreeSize : ∀ n, (tree n).val.1.numLeaves = size n)
    (H Z : C(ℝ,ℝ))
    (hHeight : Tendsto (fun n => finiteNormalizedContourHeight (tree n).val)
      atTop (𝓝 (H.comp contourIntervalInclusion)))
    (hLabel : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |((size n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n) s - Z s| < ε) :
    Tendsto (fun n => actualOrdinaryContourCodingObservation (size n) (tree n))
      atTop (𝓝 (H.comp contourIntervalInclusion,Z.comp contourIntervalInclusion,0)) := by
  have hSize' : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop := by simpa only [hTreeSize]
  have hLabel' : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n) s-Z s| < ε := by
    simpa only [hTreeSize] using hLabel
  have hObs := actual_ordinary_interpolated_labels_tendsto tree hSize' Z hLabel'
  have hErr := actual_ordinary_label_interpolation_error_tendsto tree hSize' Z hLabel'
  have hClip : ContinuousAt (fun e : ℝ≥0∞ => (min 1 e).toReal) 0 :=
    (ENNReal.continuousAt_toReal (by simp)).comp (continuousAt_const.min continuousAt_id)
  have hZero := hClip.tendsto.comp hErr
  simpa only [actualOrdinaryContourCodingObservation,hTreeSize,min_eq_right zero_le_one,
    ENNReal.toReal_zero,Function.comp_def] using hHeight.prodMk_nhds (hObs.prodMk_nhds hZero)

end WP.V5.Brownian.BC
