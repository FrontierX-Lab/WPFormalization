import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ActualGeometricTrace
import Papers.WP.Proof.Spectral.Huang.AmbientSource.PeriodizedAbelKernel

/-! The native cusp count and the surface Euler characteristic enter independently. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.ActualTraceDeterministic
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Spectral.UniformCusps
open WP.Geometry.HyperbolicCusps
open Set MeasureTheory Function
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

variable {Γ : Representation.SurfaceGroup} {m : ℕ} (C : LabelledCuspGeometry Γ m)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

private theorem weak_tail_area (Y : ℝ) (hY : 1 ≤ Y) :
    OrbitSurface.area C.lift.group (retainedSourceCuspLocus C Y)ᶜ =
      ENNReal.ofReal ((m : ℝ) / Y) := by
  rw [retainedSourceCuspLocus, compl_compl]
  let P j := C.atlas.scaling j
  let T j := OrbitSurface.projection C.lift.group ''
    ((fun z : ℍ => P j • z) '' {z : ℍ | Y < z.im})
  have hPos : 0 < Y := zero_lt_one.trans_le hY
  have hPeriod (j : Fin C.atlas.count) : T j =
      OrbitSurface.projection C.lift.group '' ((fun z : ℍ => P j • z) '' horoballStrip 1 Y) :=
    (source_cusp_period_image_at_height C j Y).symm
  have hOpen (j : Fin C.atlas.count) : IsOpen (T j) :=
    (OrbitSurface.isOpenQuotientMap_projection C.lift.group).isOpenMap _
      ((Homeomorph.smul (P j) : ℍ ≃ₜ ℍ).isOpenMap _
        (isOpen_lt continuous_const UpperHalfPlane.continuous_im))
  have hArea (j : Fin C.atlas.count) : OrbitSurface.area C.lift.group (T j) =
      ENNReal.ofReal (1 / Y) := by
    rw [hPeriod j]
    have hm : MeasurableSet ((fun z : ℍ => P j • z) '' horoballStrip 1 Y) :=
      (Homeomorph.smul (P j) : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr
        (measurableSet_horoballStrip _ _)
    rw [OrbitSurface.area_image C.lift.group hm (source_cusp_period_injective C j Y hY)]
    change volume ((Matrix.SpecialLinearGroup.mapGL ℝ (P j)) • horoballStrip 1 Y) = _
    rw [measure_smul,volume_horoballStrip _ _ hPos]
  change OrbitSurface.area C.lift.group (⋃ j,T j) = _
  have hCount : C.atlas.count = m := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr C.labels).symm
  have hDis : Pairwise (Disjoint on T) := source_cusp_height_disjoint C Y hY
  rw [measure_iUnion hDis (fun j => (hOpen j).measurableSet)]
  simp only [hArea,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    hCount,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg m),mul_one_div]

theorem weak_identity_integral (Y c : ℝ) (hY : 1 ≤ Y)
    (hf : OrbitSurface.area C.lift.group univ ≠ ⊤) :
    let E := retainedSourceCuspLocus C Y
    let I (z : ℍ) := E.indicator (fun _ => (1 : ℝ)) (OrbitSurface.projection C.lift.group z) * c
    IntegrableOn I (OrbitSurface.fundamentalDomain C.lift.group) volume ∧
      (∫ z in OrbitSurface.fundamentalDomain C.lift.group, I z) =
        ((OrbitSurface.area C.lift.group).real univ - (m : ℝ) / Y) * c := by
  let D := OrbitSurface.fundamentalDomain C.lift.group
  let π := OrbitSurface.projection C.lift.group
  let E := retainedSourceCuspLocus C Y
  let μ := (volume : Measure ℍ).restrict D
  let I (z : ℍ) := E.indicator (fun _ => (1 : ℝ)) (π z) * c
  have hπ : Measurable π := OrbitSurface.measurable_projection C.lift.group
  have hE : MeasurableSet E := (isOpen_compl_retainedSourceCuspLocus C Y).measurableSet.of_compl
  have hRead : μ (π ⁻¹' E) = OrbitSurface.area C.lift.group E := by
    rw [← Measure.map_apply hπ hE, ← OrbitSurface.area_eq_map_restrict C.lift.group
      (OrbitSurface.isFundamentalDomain C.lift.group)]
  have hI : I = (π ⁻¹' E).indicator (fun _ => c) := by
    funext z
    by_cases hz : π z ∈ E
    · simp only [I, indicator_of_mem hz, one_mul, indicator_of_mem (show z ∈ π ⁻¹' E from hz)]
    · simp only [I, indicator_of_notMem hz, zero_mul,
        indicator_of_notMem (show z ∉ π ⁻¹' E from hz)]
  have hFinite := ne_top_of_le_ne_top hf (measure_mono (subset_univ E))
  have hCf := ne_top_of_le_ne_top hf (measure_mono (subset_univ Eᶜ))
  have hSum := measure_add_measure_compl hE (μ := OrbitSurface.area C.lift.group)
  have hReal := congrArg ENNReal.toReal hSum
  have hCpos : 0 ≤ (m : ℝ) / Y := div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hY)
  have hT : OrbitSurface.area C.lift.group Eᶜ = ENNReal.ofReal ((m : ℝ) / Y) :=
    weak_tail_area C Y hY
  rw [ENNReal.toReal_add hFinite hCf, hT, ENNReal.toReal_ofReal hCpos] at hReal
  change Integrable I μ ∧ (∫ z, I z ∂μ) = _
  rw [hI, integrable_indicator_iff (hπ hE), integral_indicator (hπ hE)]
  refine ⟨integrableOn_const (by rw [hRead]; exact hFinite), ?_⟩
  rw [setIntegral_const, smul_eq_mul, measureReal_def, hRead, eq_sub_of_add_eq hReal]
  rfl

end WP.V5.AmbientSpectral
