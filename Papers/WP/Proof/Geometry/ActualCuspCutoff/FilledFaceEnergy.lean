import Papers.WP.Proof.Geometry.ActualCuspCutoff.FilledFaceDerivative
import Papers.WP.Proof.Geometry.ActualFilledWeightArea.Whole

/-! The genuine original weak energy of a piecewise Lipschitz filled
function. The actual smooth area density cancels the old conformal
weight and verifies the upper bound on the original hyperbolic surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledWeightArea WP.V5.Spectral.ModifiedArea WP.V5.Spectral.CuspRelative
open WP.V5.Spectral.UniformInjectivityPath WP.V5.Geometry.ConformalNormal
open Set Filter Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance filledFaceEnergyDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance filledFaceEnergyFree : IsCancelSMul C.lift.group ℍ := C.free
local instance filledFaceEnergyMeas : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance filledFaceEnergyBorel : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- An actual globally Lipschitz interpolant with separate interior
Lipschitz bounds on the cells has original weak energy bounded by the
cellwise modified-area cost. The original lift, fundamental domain and
computed new area are used throughout. -/
theorem filled_piecewise_lipschitz_old_weak_energy {I : Type*} [Fintype I]
    (root : FilledPoint C.lift.group) (F : (sourcePointed C root).Carrier → ℝ)
    (L : NNReal)
    (hF : let X := sourcePointed C root; letI : MetricSpace X := X.metric; LipschitzWith L F)
    (U : I → Set (FilledPoint C.lift.group)) (K : I → NNReal)
    (hU : ∀ i, IsOpen (U i))
    (hK : let X := sourcePointed C root; letI : MetricSpace X := X.metric;
      ∀ i, LipschitzOnWith (K i) F (U i))
    (hCover : ∀ᵐ p ∂areaMeasure (actualWeight C), ∃ i, p ∈ U i) :
    weakEnergy C.lift.group (fun q => (F (oldPoint C.lift.group q) : ℂ)) ≤
      ∑ i : I, ENNReal.ofReal (2*(K i : ℝ)^2)*areaMeasure (actualWeight C) (U i) := by
  let g := originalRealLift C.lift.group (fun q => F (oldPoint C.lift.group q))
  let w (q : OrbitSurface C.lift.group) := ENNReal.ofReal (oldModifiedFactor C q)
  have hw : Measurable w := (oldModifiedFactor_smooth C).continuous.measurable.ennreal_ofReal
  let κ (i : I) := ENNReal.ofReal (2*(K i : ℝ)^2)
  let ψ (i : I) : FilledPoint C.lift.group → ℝ≥0∞ := (U i).indicator (fun _ => κ i)
  let f (p : FilledPoint C.lift.group) := ∑ i : I, ψ i p
  have hψ (i : I) : Measurable (ψ i) := measurable_const.indicator (hU i).measurableSet
  have hf : Measurable f := Finset.measurable_sum _ (fun i _ => hψ i)
  let D := (volume : Measure ℍ).restrict (OrbitSurface.fundamentalDomain C.lift.group)
  let π := OrbitSurface.projection C.lift.group
  let old := oldPoint C.lift.group
  have hπ : Measurable π := OrbitSurface.measurable_projection C.lift.group
  have hold : Measurable old := (continuous_oldPoint C.lift.group).measurable
  have hOldMap : Measure.map π D = OrbitSurface.area C.lift.group := rfl
  have hCMeas : MeasurableSet {p | ∃ i, p ∈ U i} := by
    have hEq : {p | ∃ i, p ∈ U i} = ⋃ i, U i := by ext p; simp
    rw [hEq]
    exact (isOpen_iUnion hU).measurableSet
  have hCOld : ∀ᵐ q ∂OrbitSurface.area C.lift.group, ∃ i, old q ∈ U i := by
    rw [actual_weight_area_eq_modified_measure C,filledModifiedMeasure] at hCover
    have h := (ae_map_iff hold.aemeasurable hCMeas).mp hCover
    rw [modified_old_measure_eq_smooth_density C,ae_withDensity_iff hw] at h
    filter_upwards [h] with q hq
    exact hq (ENNReal.ofReal_pos.mpr (oldModifiedFactor_positive C q)).ne'
  have hCUp : ∀ᵐ z ∂D, ∃ i, old (π z) ∈ U i := by
    rw [←hOldMap] at hCOld
    exact (ae_map_iff hπ.aemeasurable (hold hCMeas)).mp hCOld
  have hG := filled_lipschitz_pullback_old_weakGradient C root F L hF
  rw [weakEnergy_eq_gradientEnergy C.lift.group hG]
  let e := Complex.equivRealProdCLM.symm
  have heX : ‖e ((1,0):Plane)‖=1 := by change ‖(1:ℂ)‖=1; simp
  have heY : ‖e ((0,1):Plane)‖=1 := by change ‖Complex.I‖=1; simp
  have hB : ∀ᵐ z ∂D, ENNReal.ofReal (z.im^2 *
      ((lineDeriv ℝ g (z.re,z.im) (1,0))^2+(lineDeriv ℝ g (z.re,z.im) (0,1))^2)) ≤
      w (π z)*f (old (π z)) := by
    filter_upwards [hCUp] with z hz
    obtain ⟨i,hi⟩ := hz
    have hP : oldProjection C (z:ℂ) = old (π z) := by
      simp only [old,π,oldProjection,UpperHalfPlane.ofComplex_apply]
    have hdx := original_lift_lineDeriv_le_on_filled_face C root F (K i) (U i) (hU i) (hK i) z
      (hP ▸ hi) (1,0)
    have hdy := original_lift_lineDeriv_le_on_filled_face C root F (K i) (U i) (hU i) (hK i) z
      (hP ▸ hi) (0,1)
    change |lineDeriv ℝ g (z.re,z.im) (1,0)| ≤ _ at hdx
    change |lineDeriv ℝ g (z.re,z.im) (0,1)| ≤ _ at hdy
    rw [heX,mul_one] at hdx
    rw [heY,mul_one] at hdy
    have hpos : 0 < oldWeight C (z:ℂ) := oldWeight_positive C _ z.im_pos
    have hSq {x : ℝ} (hx : |x| ≤ (K i : ℝ)*Real.sqrt (oldWeight C (z:ℂ))) :
        x^2 ≤ (K i : ℝ)^2*oldWeight C (z:ℂ) := by
      have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (K i).2 (Real.sqrt_nonneg _))).mpr hx
      rw [sq_abs,mul_pow,Real.sq_sqrt hpos.le] at h
      exact h
    have hCanc : z.im^2*oldWeight C (z:ℂ) = oldModifiedFactor C (π z) := by
      simp only [oldWeight,π,UpperHalfPlane.ofComplex_apply,UpperHalfPlane.coe_im]
      field_simp [z.im_ne_zero]
    have hPoint : z.im^2 * ((lineDeriv ℝ g (z.re,z.im) (1,0))^2+
        (lineDeriv ℝ g (z.re,z.im) (0,1))^2) ≤ oldModifiedFactor C (π z)*(2*(K i : ℝ)^2) := by
      calc
        _ ≤ z.im^2*((K i:ℝ)^2*oldWeight C (z:ℂ)+(K i:ℝ)^2*oldWeight C (z:ℂ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hSq hdx) (hSq hdy)) (sq_nonneg _)
        _ = (z.im^2*oldWeight C (z:ℂ))*(2*(K i:ℝ)^2) := by ring
        _ = _ := by rw [hCanc]
    have hI : κ i ≤ f (old (π z)) := by
      have h := Finset.single_le_sum (f:=fun j => ψ j (old (π z))) (fun _ _ => bot_le) (Finset.mem_univ i)
      rwa [show ψ i (old (π z)) = κ i from indicator_of_mem hi _] at h
    calc
      _ ≤ ENNReal.ofReal (oldModifiedFactor C (π z)*(2*(K i : ℝ)^2)) := ENNReal.ofReal_le_ofReal hPoint
      _ = w (π z)*κ i := ENNReal.ofReal_mul (oldModifiedFactor_positive C _).le
      _ ≤ _ := mul_le_mul' le_rfl hI
  simp only [gradientEnergy, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change (∫⁻ z, _ ∂D) ≤ _
  apply (lintegral_mono_ae hB).trans_eq
  calc
    (∫⁻ z, w (π z)*f (old (π z)) ∂D) =
        ∫⁻ q, w q*f (old q) ∂OrbitSurface.area C.lift.group := by
      rw [←hOldMap]
      exact (lintegral_map (μ:=D) (hw.mul (hf.comp hold)) hπ).symm
    _ = ∫⁻ q, f (old q) ∂modifiedOldMeasure C := by
      rw [modified_old_measure_eq_smooth_density C]
      exact (lintegral_withDensity_eq_lintegral_mul _ hw (hf.comp hold)).symm
    _ = ∫⁻ p, f p ∂areaMeasure (actualWeight C) := by
      rw [actual_weight_area_eq_modified_measure C,filledModifiedMeasure,lintegral_map hf hold]
    _ = _ := by
      unfold f
      rw [lintegral_finsetSum _ (fun i _ => hψ i)]
      apply Finset.sum_congr rfl
      intro i _
      change (∫⁻ p, (U i).indicator (fun _ => κ i) p ∂areaMeasure (actualWeight C)) = _
      rw [lintegral_indicator (hU i).measurableSet,lintegral_const,Measure.restrict_apply_univ]

end WP.V5.Spectral.PlanarCutoffs
