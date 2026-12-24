import Papers.WP.Proof.Geometry.ActualFilledNormal.StockTensorTransport
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassLocalArea

/-! The genuine stock cap map transports the original unnormalized modified
area on the whole actual chart, by preservation of its radial density. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledCapWeight WP.V5.Spectral.FilledWeightArea WP.V5.Spectral.CuspDisk
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.SourceCuspFilling
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal

private theorem centerWeight_measurable : Measurable centerWeight := by
  have htrans : Measurable transition := transition_smooth.continuous.measurable
  have hd : Measurable (WP.V5.Spectral.CuspDisk.density capCircumference) := by
    unfold WP.V5.Spectral.CuspDisk.density logDensity
    fun_prop
  have hh : Measurable diskHeight := by unfold diskHeight; fun_prop
  have hDisk : Measurable (diskFactor capCircumference) := by
    unfold diskFactor
    exact measurable_const.ite (measurableSet_singleton (0:ℂ)) (by fun_prop)
  unfold centerWeight
  fun_prop

private theorem radial_stock_measure_map (L : ℂ ≃ₗᵢ[ℝ] ℂ) :
    let B := {z : ℂ | ‖z‖ < fillRadius}
    let μ := ((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (centerWeight z))).restrict B
    μ.map L = μ := by
  intro B μ
  let w := fun z => ENNReal.ofReal (centerWeight z)
  have hw : Measurable w := centerWeight_measurable.ennreal_ofReal
  have hB : MeasurableSet B := measurableSet_lt continuous_norm.measurable measurable_const
  have hM := L.measurePreserving
  have hLift : (L : ℂ → ℂ) ⁻¹' B = B := by
    ext z
    change ‖L z‖ < fillRadius ↔ ‖z‖ < fillRadius
    rw [L.norm_map]
  have hEq : w ∘ (L : ℂ → ℂ) = w := by
    funext z
    exact congrArg ENNReal.ofReal (original_centerWeight_eq_of_norm_eq (L.norm_map z))
  ext s hs
  change Measure.map (L : ℂ → ℂ) ((volume.withDensity w).restrict B) s =
    (volume.withDensity w).restrict B s
  have hS := hs.preimage hM.measurable
  rw [Measure.map_apply hM.measurable hs,Measure.restrict_apply hS,Measure.restrict_apply hs,
    withDensity_apply _ (hS.inter hB),withDensity_apply _ (hs.inter hB)]
  have h := setLIntegral_map (hs.inter hB) hw hM.measurable (μ := (volume : Measure ℂ))
  rw [hM.map_eq,preimage_inter,hLift] at h
  change (∫⁻ z in s ∩ B, w z ∂volume) =
    (∫⁻ z in (L : ℂ → ℂ) ⁻¹' s ∩ B, (w ∘ (L : ℂ → ℂ)) z ∂volume) at h
  rw [hEq] at h
  exact h.symm

section ArbitraryArea
variable (G K : Subgroup SL(2, ℝ))
  [DiscreteTopology G] [IsCancelSMul G ℍ] [DiscreteTopology K] [IsCancelSMul K ℍ]
local instance stockClassFirstMeasurable : MeasurableSpace (FilledPoint G) := borel _
local instance stockClassFirstBorel : BorelSpace (FilledPoint G) := ⟨rfl⟩
local instance stockClassSecondMeasurable : MeasurableSpace (FilledPoint K) := borel _
local instance stockClassSecondBorel : BorelSpace (FilledPoint K) := ⟨rfl⟩

/-- This is the original modified area on the actual cap chart, with the
same area density and the original outer coordinate radius on both sides. -/
theorem classStockCuspMap_area (c : ParabolicCuspClass G) (d : ParabolicCuspClass K)
    (L : ℂ ≃ₗᵢ[ℝ] ℂ) :
    let e := classStockCuspMap G K c d L
    ((areaMeasure (groupActualWeight G)).restrict e.source).map e = (areaMeasure (groupActualWeight K)).restrict e.target := by
  intro e
  let A := centerFilledChart G c
  let B := centerFilledChart K d
  let μ := (volume.withDensity (fun z : ℂ => ENNReal.ofReal (centerWeight z))).restrict
    {z : ℂ | ‖z‖ < fillRadius}
  have hA : μ.map A.symm = (areaMeasure (groupActualWeight G)).restrict A.source := by
    have h := group_area_chart_map G (newPoint G c)
    change ((volume.withDensity (fun z : ℂ => ENNReal.ofReal (centerWeight z))).restrict A.target).map A.symm =
      (areaMeasure (groupActualWeight G)).restrict A.source at h
    rw [show A.target = _ from centerFilledChart_target G c] at h
    exact h
  have hB : μ.map B.symm = (areaMeasure (groupActualWeight K)).restrict B.source := by
    have h := group_area_chart_map K (newPoint K d)
    change ((volume.withDensity (fun z : ℂ => ENNReal.ofReal (centerWeight z))).restrict B.target).map B.symm =
      (areaMeasure (groupActualWeight K)).restrict B.source at h
    rw [show B.target = _ from centerFilledChart_target K d] at h
    exact h
  have hAinv : AEMeasurable A.symm μ := by
    have hEq : A.target = {z : ℂ | ‖z‖ < fillRadius} := centerFilledChart_target _ _
    unfold μ
    rw [← hEq]
    exact A.continuousOn_symm.aemeasurable A.open_target.measurableSet
  have hBinv : AEMeasurable B.symm μ := by
    have hEq : B.target = {z : ℂ | ‖z‖ < fillRadius} := centerFilledChart_target _ _
    unfold μ
    rw [← hEq]
    exact B.continuousOn_symm.aemeasurable B.open_target.measurableSet
  have hL : μ.map (L : ℂ → ℂ) = μ := radial_stock_measure_map L
  have hMeasE : AEMeasurable e (μ.map A.symm) := by
    rw [hA,← classStockCuspMap_source G K c d L]
    exact e.continuousOn.aemeasurable e.open_source.measurableSet
  rw [classStockCuspMap_source G K c d L,classStockCuspMap_target G K c d L,← hA,← hB,
    AEMeasurable.map_map_of_aemeasurable hMeasE hAinv]
  have hComp : ((e : FilledPoint G → FilledPoint K) ∘ A.symm)
      =ᵐ[μ] B.symm ∘ (L : ℂ → ℂ) := by
    have hDisk : MeasurableSet {z : ℂ | ‖z‖ < fillRadius} :=
      measurableSet_lt continuous_norm.measurable measurable_const
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℂ).withDensity
      (fun z => ENNReal.ofReal (centerWeight z))) hDisk] with z hz
    change B.symm (L (A (A.symm z))) = B.symm (L z)
    rw [A.right_inv (by rw [show A.target = {z : ℂ | ‖z‖ < fillRadius} from centerFilledChart_target _ _]; exact hz)]
  rw [Measure.map_congr hComp,← AEMeasurable.map_map_of_aemeasurable (g := B.symm) (f := (L : ℂ → ℂ))
    (show AEMeasurable B.symm (μ.map (L : ℂ → ℂ)) by rwa [hL])
    (L.continuous.measurable.aemeasurable : AEMeasurable (L : ℂ → ℂ) μ), hL]

end ArbitraryArea

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance stockMeasureFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance stockMeasureFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance stockMeasureSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance stockMeasureSecondFree : IsCancelSMul D.lift.group ℍ := D.free
local instance stockMeasureFirst : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance stockBorelFirst : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩
local instance stockMeasureSecond : MeasurableSpace (FilledPoint D.lift.group) := borel _
local instance stockBorelSecond : BorelSpace (FilledPoint D.lift.group) := ⟨rfl⟩

/-- This is the original modified area on the actual cap chart, with the
same area density and the original outer coordinate radius on both sides. -/
theorem actualStockCuspMap_area (j : Fin C.atlas.count) (k : Fin D.atlas.count)
    (L : ℂ ≃ₗᵢ[ℝ] ℂ) :
    let e := actualStockCuspMap C D j k L
    ((filledModifiedMeasure C).restrict e.source).map e = (filledModifiedMeasure D).restrict e.target := by
  intro e
  have h := classStockCuspMap_area C.lift.group D.lift.group (sourceCuspEquiv C j) (sourceCuspEquiv D k) L
  rw [groupActualWeight_area_eq_filledModified C,groupActualWeight_area_eq_filledModified D] at h
  exact h

end WP.V5.Spectral.ActualFilledNormal
