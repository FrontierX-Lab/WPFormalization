import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.MarkedBlackRootSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.Results

/-! At the ordinary black root, the native prefix likelihood telescopes
against the final black cut. The exact density on each actual stopped
angle cell is the power of the critical leaf weight. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common Common.Followup FixedCutProduct FirstHalfFactor RootCone SourceTail
open WP.V5.Brownian.TerminalDictionary

private theorem prefixTerminal_last (h : ℕ) (θ : ℝ) (p : PrefixData (h+1)) :
    prefixTerminal θ (h+1) p = continuationType (p (Fin.last h)) := by
  induction h generalizing θ with
  | zero => rfl
  | succ h ih => exact ih (continuationType (p 0)) (fun j => p j.succ)

def prefixCellReadout (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1))
    (x : WP.V5.BC.Coordinates (c.val.plug .nil)) : PrefixData (h+1) :=
  legacyPrefixToData (h+1) ⟨c,x⟩

theorem measurable_prefixCellReadout (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1)) :
    Measurable (prefixCellReadout h c) :=
  (measurable_legacyPrefixToData (h+1)).comp (WP.V5.BC.measurable_sigma_inclusion c)

/-- Original finite angle cell with the exact earlier-edge exclusions and
the parent's closed terminal half inequality of the genuine first cut. -/
def halfStoppedPrefixCell (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1)) :
    Set (WP.V5.BC.Coordinates (c.val.plug .nil)) :=
  {x | WP.V5.BC.Admissible halfType.val (c.val.plug .nil) x ∧
    continuationType (prefixCellReadout h c x (Fin.last h)) ≤ halfType.val ∧
    NoEarlierCut h (prefixCellReadout h c x)}

theorem measurableSet_halfStoppedPrefixCell (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1)) :
    MeasurableSet (halfStoppedPrefixCell h c) := by
  have hr := measurable_prefixCellReadout h c
  have hterminal : Measurable (fun x => continuationType (prefixCellReadout h c x (Fin.last h))) :=
    measurable_snd.fst.snd.comp ((measurable_pi_apply (Fin.last h)).comp hr)
  exact (WP.V5.BC.measurableSet_admissible _ _).inter
    ((measurableSet_le hterminal measurable_const).inter ((measurableSet_earlierFree h).preimage hr))

/-- All original retained coordinates of a native stopped prefix are
strict almost everywhere for its own restricted angular volume. -/
theorem ae_halfStoppedPrefixCell_strict (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1)) :
    ∀ᵐ x ∂(WP.V5.BC.angleVolume (c.val.plug .nil)).restrict (halfStoppedPrefixCell h c),
      Common.StrictAdmissible halfType.val (c.val.plug .nil) x := by
  filter_upwards [ae_restrict_mem (measurableSet_halfStoppedPrefixCell h c),
    ae_restrict_of_ae (angleVolume_ae_nonzero (c.val.plug .nil))] with x hx hzero
  exact admissible_strict_of_nonzero _ _ _
    ((legacy_admissible _ _ _).mp hx.1) hzero

private theorem half_stopped_cell_density (h : ℕ) (c : WP.V5.BC.PrefixIndex (h+1))
    (x : WP.V5.BC.Coordinates (c.val.plug .nil)) :
    (halfStoppedPrefixCell h c).indicator (fun _ => ENNReal.ofReal WP.V5.BC.criticalXi ^ c.val.sideLeaves) x =
      WP.V5.BC.infinitePrefixDensity halfType.val c.val x *
        (earlierFree h).indicator (terminalConeWeight h halfType) (prefixCellReadout h c x) := by
  classical
  let p := prefixCellReadout h c x
  let β := continuationType (p (Fin.last h))
  let θ := halfType.val
  have hβ : WP.V5.BC.terminalType θ c.val x = β := by
    rw [← legacyPrefixToData_terminal θ (h+1) ⟨c,x⟩, prefixTerminal_last]
    rfl
  by_cases hadm : WP.V5.BC.Admissible θ (c.val.plug .nil) x
  · by_cases hearly : NoEarlierCut h p
    · by_cases hlast : β ≤ θ
      · have hmem : x ∈ halfStoppedPrefixCell h c := ⟨hadm,hlast,hearly⟩
        have hb : β ∈ Ico (0 : ℝ) Real.pi := hβ ▸ WP.V5.BC.terminalType_bounds θ c.val x hadm
        have hb' : 0 < WP.V5.BC.criticalH β := WP.V5.BC.criticalH_pos _ hb
        have hθ : 0 < WP.V5.BC.criticalH θ := WP.V5.BC.criticalH_pos _ halfType.property
        have hξ : 0 ≤ WP.V5.BC.criticalXi := WP.V5.BC.criticalXi_pos.le
        rw [indicator_of_mem hmem,
          indicator_of_mem (show p ∈ earlierFree h from hearly),
          WP.V5.BC.infinitePrefixDensity_telescope, ite_eq_left hadm, hβ]
        change ENNReal.ofReal WP.V5.BC.criticalXi ^ c.val.sideLeaves =
          ENNReal.ofReal (WP.V5.BC.criticalXi ^ c.val.sideLeaves * WP.V5.BC.criticalH β /
            WP.V5.BC.criticalH θ) * (if β ≤ θ then coneFactor (validAngle β).val θ else 0)
        rw [ite_eq_left hlast, validAngle_of_valid _ hb, coneFactor, ← legacy_H, ← legacy_H,
          ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (pow_nonneg hξ _) hb'.le) hθ.le),
          ← ENNReal.ofReal_pow hξ]
        congr 1
        field_simp
      · rw [indicator_of_notMem (fun hc => hlast hc.2.1),
          indicator_of_mem (show p ∈ earlierFree h from hearly)]
        change 0 = _ * (if β ≤ θ then coneFactor (validAngle β).val θ else 0)
        rw [ite_eq_right hlast, mul_zero]
    · rw [indicator_of_notMem (fun hc => hearly hc.2.2),
        indicator_of_notMem (show p ∉ earlierFree h from hearly), mul_zero]
  · rw [indicator_of_notMem (fun hc => hadm hc.1),
      WP.V5.BC.infinitePrefixDensity_telescope, ite_eq_right hadm, zero_mul]

/-- Explicit native cell decomposition of the same half-type first-cut
prefix measure. It retains each true geometric cut decision and the exact
power of the number of original leaves. -/
theorem earliestPrefixMeasure_halfType_cells (h : ℕ) :
    earliestPrefixMeasure h halfType =
      Measure.sum (fun c : WP.V5.BC.PrefixIndex (h+1) =>
        (ENNReal.ofReal WP.V5.BC.criticalXi ^ c.val.sideLeaves) •
          ((WP.V5.BC.angleVolume (c.val.plug .nil)).restrict (halfStoppedPrefixCell h c)).map
            (prefixCellReadout h c)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  let g := (earlierFree h).indicator (fun p => terminalConeWeight h halfType p * f p)
  have hg : Measurable g :=
    ((measurable_terminalConeWeight h halfType).mul hf).indicator (measurableSet_earlierFree h)
  rw [earliestPrefixMeasure, ← lintegral_indicator (measurableSet_earlierFree h), cutPrefixMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_terminalConeWeight h halfType)
      (hf.indicator (measurableSet_earlierFree h))]
  have hMul : terminalConeWeight h halfType * (earlierFree h).indicator f = g := by
    ext p
    by_cases hp : p ∈ earlierFree h <;> simp [g,hp,Pi.mul_apply]
  rw [hMul, ← local_product_markov_cylinders halfType (h+1), lintegral_map hg (measurable_legacyPrefixToData (h+1)),
    WP.V5.BC.infinitePrefixMeasure, lintegral_sum_measure, lintegral_sum_measure]
  apply tsum_congr
  intro c
  have hr := measurable_prefixCellReadout h c
  have hLegacy : Measurable (fun q : WP.V5.BC.PrefixSpace (h+1) => g (legacyPrefixToData (h+1) q)) :=
    hg.comp (measurable_legacyPrefixToData (h+1))
  have hReadout : Measurable (fun x => f (prefixCellReadout h c x)) := hf.comp hr
  have hCell : Measurable (fun x : WP.V5.BC.Coordinates (c.val.plug .nil) =>
      g (legacyPrefixToData (h+1) ⟨c,x⟩)) := hLegacy.comp (WP.V5.BC.measurable_sigma_inclusion c)
  rw [lintegral_map hLegacy (WP.V5.BC.measurable_sigma_inclusion c),
    WP.V5.BC.infinitePrefixComponent, lintegral_smul_measure,
    lintegral_map hf (hr), ← lintegral_indicator (measurableSet_halfStoppedPrefixCell h c),
    smul_eq_mul, ← lintegral_const_mul _ (hReadout.indicator (measurableSet_halfStoppedPrefixCell h c)),
    lintegral_withDensity_eq_lintegral_mul _ (WP.V5.BC.measurable_infinitePrefixDensity _ _) hCell]
  apply lintegral_congr
  intro x
  change WP.V5.BC.infinitePrefixDensity halfType.val c.val x * g (prefixCellReadout h c x) =
    (ENNReal.ofReal WP.V5.BC.criticalXi ^ c.val.sideLeaves) *
      (halfStoppedPrefixCell h c).indicator (f ∘ prefixCellReadout h c) x
  have hg' : g (prefixCellReadout h c x) =
      (earlierFree h).indicator (terminalConeWeight h halfType) (prefixCellReadout h c x) *
        f (prefixCellReadout h c x) := by
    by_cases hp : prefixCellReadout h c x ∈ earlierFree h <;> simp [g,hp]
  rw [hg', ← mul_assoc, ← half_stopped_cell_density]
  by_cases hx : x ∈ halfStoppedPrefixCell h c <;> simp [hx]

/-- The original stopped native angle cells compute the entire first-cut
law under every Borel readout, keeping the same finite branch coordinates. -/
theorem map_cutRecordMeasure_halfType_eq_stopped_cells {A : Type*} [MeasurableSpace A]
    (F : CutRecord → A) (hF : Measurable F) :
    (cutRecordMeasure halfType).map F =
      Measure.sum (fun h =>
        Measure.sum (fun c : WP.V5.BC.PrefixIndex (h+1) =>
          (ENNReal.ofReal WP.V5.BC.criticalXi ^ c.val.sideLeaves) •
            ((WP.V5.BC.angleVolume (c.val.plug .nil)).restrict (halfStoppedPrefixCell h c)).map
              (F ∘ recordMk h ∘ prefixCellReadout h c))) := by
  rw [cutRecordMeasure, Measure.map_sum hF.aemeasurable]
  apply congrArg Measure.sum
  funext h
  have hRecord := (hF.comp (measurable_recordMk h))
  rw [Measure.map_map hF (measurable_recordMk h),
    earliestPrefixMeasure_halfType_cells, Measure.map_sum hRecord.aemeasurable]
  apply congrArg Measure.sum
  funext c
  rw [Measure.map_smul _ hRecord.aemeasurable,
    Measure.map_map hRecord (measurable_prefixCellReadout h c)]
  rfl

/-- Exact marked marginal on the actual stopped cells. This keeps the literal
selected port and the original angles. The measure still uses the full prefix cells. -/
theorem map_blackMutantAtFirstCut_eq_stopped_cells :
    (cutRecordMeasure halfType).map blackMutantAtFirstCut =
      Measure.sum (fun h =>
        Measure.sum (fun c : WP.V5.BC.PrefixIndex (h+1) =>
          (ENNReal.ofReal WP.V5.BC.criticalXi ^ c.val.sideLeaves) •
            ((WP.V5.BC.angleVolume (c.val.plug .nil)).restrict (halfStoppedPrefixCell h c)).map
              (blackMutantAtFirstCut ∘ recordMk h ∘ prefixCellReadout h c))) :=
  map_cutRecordMeasure_halfType_eq_stopped_cells blackMutantAtFirstCut measurable_blackMutantAtFirstCut

end WP.V5.Brownian.BC.OrdinaryOffspring
