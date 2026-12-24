import Papers.WP.Proof.Geometry.ActualCuspCutoff.CompactifiedCapacitorMass
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.OldProjection.Calibration
import Papers.WP.Proof.Geometry.ActualFilledGradient.Energy
import Papers.WP.Proof.Spectral.Funnel.Energy.ActualFunnelWeakDirichlet

/-! Smooth tests on the actual conformal filling restrict to the complete
closed form with their exact Dirichlet energy and larger old L² mass. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.PlanarCutoffs

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Manifold ContDiff _root_.Topology
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledGradient
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.FilledWeightArea WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Geometry.ConformalNormal WP.V5.Task2.CriticalMoving WP.V5.DenseSpectral

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance smoothCapDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance smoothCapFree : IsCancelSMul C.lift.group ℍ := C.free
local instance smoothCapMeasurable : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance smoothCapBorel : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩
local instance smoothCapCompact : CompactSpace (FilledPoint C.lift.group) :=
  normal_source_filling_compact C

theorem filled_smooth_test_restricts
    (F : FilledPoint C.lift.group → ℂ)
    (hF : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (⊤ : ℕ∞) F) :
    ActualPDE.IsSmoothSquareIntegrable C.lift.group (F ∘ oldPoint C.lift.group) := by
  let S := C.lift.group
  let μ := ActualPDE.surfaceArea S
  let f := F ∘ oldPoint S
  constructor
  · intro z hz
    have ha := real_contMDiffAt_of_complex (oldProjection_analyticAt C z hz)
    have hc : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (⊤ : ℕ∞) (F ∘ oldProjection C) z :=
      (hF (oldProjection C z)).comp z (ha.of_le (by simp))
    have hfun : ActualPDE.zeroExtendedLift S f =ᶠ[𝓝 z] F ∘ oldProjection C := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
      unfold ActualPDE.zeroExtendedLift oldProjection
      rw [dite_eq_left hw]
      change f (OrbitSurface.projection S ⟨w,hw⟩) =
        f (OrbitSurface.projection S (UpperHalfPlane.ofComplex w))
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    exact ((contMDiffAt_iff_contDiffAt.mp hc).congr_of_eventuallyEq hfun).contDiffWithinAt
  · let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr (source_actual_area_finite C)⟩
    obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuous.continuousOn
    have hf : Continuous f := hF.continuous.comp (continuous_oldPoint S)
    exact MemLp.of_bound hf.aestronglyMeasurable B
      (Eventually.of_forall fun q => hB _ (mem_univ (oldPoint S q)))

private theorem filledSmoothTest_density_old (F : FilledPoint C.lift.group → ℂ)
    (q : OrbitSurface C.lift.group) :
    actualFilledDensity C (extendFunction C (F ∘ oldPoint C.lift.group)) (oldPoint C.lift.group q) =
      actualFilledDensity C F (oldPoint C.lift.group q) := by
  let p := oldPoint C.lift.group q
  let U := range (oldPoint C.lift.group)
  let i := chartIndex (actualAtlas C) p
  let e := (actualAtlas C).chart i
  have hp : p ∈ U := ⟨q,rfl⟩
  have hOpen : IsOpen U := (oldPoint_isOpenEmbedding C.lift.group).isOpen_range
  have he : p ∈ e.source := chartIndex_mem (actualAtlas C) p
  have hNear : ∀ᶠ z in 𝓝 (e p), e.symm z ∈ U := by
    apply (e.continuousOn_symm.continuousAt
      (e.open_target.mem_nhds (e.map_source he))).eventually
    rw [e.left_inv he]
    exact hOpen.mem_nhds hp
  have hfun : (fun z => extendFunction C (F ∘ oldPoint C.lift.group) (e.symm z)) =ᶠ[𝓝 (e p)]
      fun z => F (e.symm z) := by
    filter_upwards [hNear] with z hz
    obtain ⟨x,hx⟩ := hz
    rw [←hx, extendFunction_old]
    rfl
  change euclideanEnergy (fun z => extendFunction C (F ∘ oldPoint C.lift.group) (e.symm z))
    (e p) / pointWeight (actualWeight C) p =
      euclideanEnergy (fun z => F (e.symm z)) (e p) / pointWeight (actualWeight C) p
  unfold euclideanEnergy
  rw [(hfun.fderiv_eq (𝕜 := ℝ))]

/-- A smooth compact test has exactly the same form energy when restricted,
and its old norm dominates the capped norm. This proves the two comparisons
on one pair of actual measures without spectral convergence assumptions. -/
theorem original_form_and_mass_of_smooth_filled_test
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
    (F : FilledPoint C.lift.group → ℂ)
    (hF : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (⊤ : ℕ∞) F)
    (e : ℝ) (he : 0 < e) (hes : e ≤ 1/4) :
    let S := C.lift.group
    let f := F ∘ oldPoint S
    let hf := (filled_smooth_test_restricts C F hF).2
    ActualDualEnergy.energy S hG (hf.toLp f) =
      (∫⁻ p, ENNReal.ofReal (actualFilledDensity C F p) ∂areaMeasure (actualWeight C)) ∧
      (∫⁻ p, ENNReal.ofReal (‖F p‖^2) ∂filledMeasure C e he) ≤
        ENNReal.ofReal (‖hf.toLp f‖^2) := by
  intro S f hf
  have hS := filled_smooth_test_restricts C F hF
  constructor
  · rw [ApprovedClassical.actual_form_dictionary S hG f hf,
      WP.V5.Spectral.FunnelModes.actual_smooth_weakEnergy_eq_quotient_density S f hS,
      ← actual_filled_dirichlet_energy C f (hS.1.of_le (by simp))]
    rw [actual_weight_area_eq_modified_measure C, filledModifiedMeasure,
      (oldPoint_isOpenEmbedding S).measurableEmbedding.lintegral_map,
      (oldPoint_isOpenEmbedding S).measurableEmbedding.lintegral_map]
    exact lintegral_congr (fun q => congrArg ENNReal.ofReal (filledSmoothTest_density_old C F q))
  · rw [filledMeasure_lintegral C e he _ ((hF.continuous.measurable.norm.pow_const (2 : ℕ)).ennreal_ofReal),
      ← WP.Spectral.RelativeGeodesic.l2_square_mass_eq (ActualPDE.surfaceArea S) hf]
    exact lintegral_mono' (regularizedMeasure_le_original C e he hes) le_rfl

end WP.V5.Spectral.PlanarCutoffs
