import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalScreenedCapStarCensus
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalScreenedCapRootExpectation
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalScreenedCapProfile

/-! The actual rooted count in (X.2) and its marked length disintegration
are integrated under the same Weil–Petersson probability measure. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option warningAsError true
open Set MeasureTheory
open scoped MatrixGroups ENNReal BigOperators
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Joint WP.V5.GenuineChildCut WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.V5.RawFibre
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.PositivePlanar WP.RandomGeometry
open WP.V5.OuterAssembly WP.V5.Local.FN WP.V5.Local.CutSlot
open WP.V5.CutEdgeReindex WP.V5.Local.SurfaceRooting WP.V5.ActualCutFibres
open WP.V5.Local.ParabolicMean WP.V5.ActualSupportRegularity

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W) {g n : ℕ} (hs : WP.Stable g n)
  (j : ℕ) (hCap : WP.Stable 0 (j + 3))
  (Jcap : JointBorderedTypeSource (S.typeSource 0 (j + 3) hCap) (oneWaistFace (j + 2)))
  (σ : Set (TotalModuli (W.typeData 0 (j + 3) hCap).referencePeripheral (oneWaistFace (j + 2))))

local notation "ref" => ClassicalWPTypeSource.referencePeripheral (W.typeData 0 (j + 3) hCap)
local notation "marks" => TotalModuli ref (oneWaistFace (j + 2))
local notation "onSet" => {Y : marks | totalModuliScalar ref (offIntrinsicFrickeScreen ref σ)
  (offIntrinsicFrickeScreen_conjugate ref σ) (oneWaistFace (j + 2)) Y = 0}
local notation "weight(" t ")" => (ENNReal.ofReal (localFiniteCapArea j) -
  ENNReal.ofReal (((j : ℝ) + 2) * Real.exp (-t)))

set_option maxHeartbeats 2500000 in
-- The marked integral unfolds the original normalized cusp-cut measure.
open scoped Classical in
include hs in
private theorem screened_marked_integral_normalization
    (hg : 2 ≤ g) (hvol : 0 < WP.volumeModel P g n) (d L t : ℝ)
    (hOn : MeasurableSet onSet) :
    originalCapMarkedIntegral Jcap L (prelimitCapWaistDensity P g n (j + 2))
      (originalScreenedCapMarkTest (W.typeData 0 (j + 3) hCap) σ d L t) =
      (ENNReal.ofReal (physicalArea g n * WP.volumeModel P g n))⁻¹ *
        (weight(t) * ((n.choose (j + 2) : ℝ≥0∞) *
          ∫⁻ x : PositiveLengths 1, if d ≤ x.val 0 then ENNReal.ofReal (x.val 0) *
            (ENNReal.ofReal (oneBoundaryEnd P g (n-(j + 2)) (x.val 0)) *
              ∫⁻ Y : marks, if Y ∈ onSet then (1 : ℝ≥0∞) else 0
                ∂Jcap.kernel (oneWaistLengthFace (j + 2) x))
            else 0 ∂orderedLengthMeasure 1 L)) := by
  let denom := ENNReal.ofReal (physicalArea g n * WP.volumeModel P g n)
  let ν (x : PositiveLengths 1) := Jcap.kernel (oneWaistLengthFace (j + 2) x)
  have hD : denom⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (physicalArea_pos g n hs) hvol))
  have hW : weight(t) ≠ ⊤ := ne_of_lt (tsub_le_self.trans_lt ENNReal.ofReal_lt_top)
  have hBox : ∀ᵐ x ∂orderedLengthMeasure 1 L, x ∈ physicalBox 1 L :=
    ae_restrict_mem (WP.V5.RootRegularity.measurableSet_physicalBox 1 L)
  rw [originalCapMarkedIntegral, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    ← lintegral_const_mul' _ _ hW, ← lintegral_const_mul' _ _ hD]
  apply lintegral_congr_ae
  filter_upwards [hBox] with x hx
  by_cases hd : d ≤ x.val 0
  · have hxI : x.val 0 ∈ Icc d L := ⟨hd, hx 0⟩
    have hTest : ∀ Y : marks,
        originalScreenedCapMarkTest (W.typeData 0 (j + 3) hCap) σ d L t (x, Y) =
          (weight(t)) * (Set.indicator onSet (fun _ => (1 : ℝ≥0∞)) Y) := by
      intro Y
      by_cases hY : Y ∈ onSet
      · have hPair : (x, Y) ∈ {q : PositiveLengths 1 × marks |
            q.1.val 0 ∈ Icc d L ∧ totalModuliScalar ref (offIntrinsicFrickeScreen ref σ)
              (offIntrinsicFrickeScreen_conjugate ref σ) (oneWaistFace (j + 2)) q.2 = 0} :=
          ⟨hxI, hY⟩
        simp only [originalScreenedCapMarkTest, indicator_of_mem hPair,
          indicator_of_mem hY, mul_one]
      · simp only [originalScreenedCapMarkTest, indicator_of_notMem hY, mul_zero]
        apply indicator_of_notMem
        exact fun h => hY h.2
    have hOne : ∀ Y : marks, (if Y ∈ onSet then (1 : ℝ≥0∞) else 0) =
        Set.indicator onSet (fun _ => (1 : ℝ≥0∞)) Y := by
      intro Y
      by_cases hY : Y ∈ onSet
      · rw [ite_eq_left hY, indicator_of_mem hY]
      · rw [ite_eq_right hY, indicator_of_notMem hY]
    have hMass :
        (∫⁻ Y : marks, if totalModuliScalar ref (offIntrinsicFrickeScreen ref σ)
          (offIntrinsicFrickeScreen_conjugate ref σ) (oneWaistFace (j + 2)) Y = 0
          then (1 : ℝ≥0∞) else 0 ∂Jcap.kernel (oneWaistLengthFace (j + 2) x)) = ν x onSet :=
      (lintegral_congr hOne).trans (lintegral_indicator_fun_one hOn)
    simp only [ite_eq_left hd, lintegral_congr hTest, lintegral_const_mul' _ _ hW,
      lintegral_indicator_fun_one hOn, originalCapMarkMeasure,
      Measure.smul_apply, smul_eq_mul, hMass]
    change ENNReal.ofReal (prelimitCapWaistDensity P g n (j + 2) (x.val 0)) *
          (weight(t) * ((ν x univ)⁻¹ * ν x onSet)) =
        denom⁻¹ * (weight(t) * ((n.choose (j + 2) : ℝ≥0∞) *
          (ENNReal.ofReal (x.val 0) * (ENNReal.ofReal (oneBoundaryEnd P g (n-(j + 2)) (x.val 0)) *
            ν x onSet))))
    have hNorm := original_one_waist_normalized_mask_density hg hc W S hs hCap Jcap onSetᶜ hvol x
    rw [compl_compl] at hNorm
    calc
      _ = weight(t) * (ENNReal.ofReal (prelimitCapWaistDensity P g n (j + 2) (x.val 0)) *
          ((ν x univ)⁻¹ * ν x onSet)) := by ac_rfl
      _ = _ := (congrArg (fun z : ℝ≥0∞ => weight(t) * z) hNorm).trans (by ac_rfl)
  · have hZero : ∀ Y : marks,
        originalScreenedCapMarkTest (W.typeData 0 (j + 3) hCap) σ d L t (x, Y) = 0 := by
      intro Y
      apply indicator_of_notMem
      exact fun h => hd h.1.1
    simp only [ite_eq_right hd, lintegral_congr hZero, lintegral_zero, mul_zero]

set_option maxHeartbeats 2500000 in
-- The census and marked measure are reindexed across the original cap fibre.
open scoped Classical in
/-- The finite-genus expected number of the original screened rooted
caps equals the same normalized WP intensity tested by the physical
screened area, with the literal paper density. -/
theorem actual_wp_native_screened_expectation_eq_marked_integral
    (hg₃ : 3 ≤ g) (hvol : 0 < WP.volumeModel P g n)
    (d L t : ℝ) (ht : 0 ≤ t)
    (hA : 2 * ENNReal.ofReal (localFiniteCapArea j) < ENNReal.ofReal (physicalArea g n))
    (hσ : MeasurableSet σ) {m : ℕ}
    (b : Fin m → Deck (W.typeData 0 (j + 3) hCap).reference.val)
    (hb : Subgroup.closure (range b) = ⊤) :
    let accepts := fun p : WaistSideRoot =>
      groupInIntrinsicFrickeScreen ref (oneWaistFace (j + 2)) σ (waistSideGroup p) ∧
        ¬waistSideDeepCusp p t
    (∫⁻ Γ, nativeOpenCapRootCount accepts j d L Γ ∂surfaceRootedWPLaw SB g n hs) =
      originalCapMarkedIntegral Jcap L (prelimitCapWaistDensity P g n (j + 2))
        (originalScreenedCapMarkTest (W.typeData 0 (j + 3) hCap) σ d L t) := by
  have hArea (X : G.Moduli g n (fun _ => 0)) :
      2 * ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) < area (SB.group g n hs X) univ := by
    rw [SB.actualArea g n hs X]
    exact hA
  dsimp only
  rw [actual_wp_native_screened_expectation_eq_frame_census A hc W hs ref σ hσ b hb j d L t hArea]
  obtain ⟨U, _, hFrame, hCut⟩ := original_screened_frame_census_eq_star_integrals A hc W S hs
    j hCap Jcap σ hg₃ d L t ht hA hσ b hb
  have hOn := (measurableSet_singleton (0 : ℝ≥0∞)).preimage
    (totalScalar_measurable_of_quotient_borel ref
      (offIntrinsicFrickeScreen ref σ) (offIntrinsicFrickeScreen_conjugate ref σ)
      (measurable_offIntrinsicFrickeScreen ref σ b hb hσ) (oneWaistFace (j + 2))
      (totalQuotientBorel_of_classical ref (oneWaistFace (j + 2))))
  rw [lintegral_congr hFrame, screened_marked_integral_normalization A hc W S hs j hCap Jcap σ
    (by omega : 2 ≤ g) hvol d L t hOn]
  have hApos := physicalArea_pos g n hs
  have hAfinite : (ENNReal.ofReal (physicalArea g n))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hApos)
  have hW : weight(t) ≠ ⊤ := ne_of_lt (tsub_le_self.trans_lt ENNReal.ofReal_lt_top)
  have hWP : G.wpMeasure g n (fun _ => 0) univ = ENNReal.ofReal (WP.volumeModel P g n) := by
    rw [← ENNReal.ofReal_toReal (G.finite_volume g n _ hs (fun _ => le_rfl))]
    exact congrArg ENNReal.ofReal (WP.Geometry.cuspVolume_eq_volumeModel P G g n hs)
  have hScale :
      (ENNReal.ofReal (physicalArea g n))⁻¹ * (ENNReal.ofReal (WP.volumeModel P g n))⁻¹ =
        (ENNReal.ofReal (physicalArea g n * WP.volumeModel P g n))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hApos, ← ENNReal.ofReal_inv_of_pos hvol,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hApos.le),
      ← ENNReal.ofReal_inv_of_pos (mul_pos hApos hvol)]
    congr 1
    field_simp
  rw [lintegral_const_mul' _ _ hAfinite, lintegral_const_mul' _ _ hW,
    wpProbability, lintegral_smul_measure, smul_eq_mul, hWP, hCut, ← hScale]
  ac_rfl

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
