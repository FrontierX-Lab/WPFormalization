import Papers.WP.Proof.Spectral.ActualFilledLowSpace.OldReal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledLowSpace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.RawLowSpace WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledLinearH1
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.ModifiedArea WP.V5.Spectral.WeakRealForm
open WP.V5.Spectral.ShortCollarSelection WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance weakTransportDiscrete : DiscreteTopology C.lift.group:=C.discrete
local instance weakTransportFree : IsCancelSMul C.lift.group ℍ:=C.free
local instance weakTransportFiniteArea : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group):=⟨(source_actual_area_finite C).lt_top⟩
local instance weakTransportMeasurable : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance weakTransportBorel : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩
variable (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))

open WP.V5.Spectral.FilledRayleigh WP.V5.Spectral.FilledLocalH1 WP.V5.Spectral.NormalWeakH1
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

lemma oldReal_original_rayleigh (t:ℝ) (ht:0 ≤ t) (v:realPartSpace (filledLowSpace C hG t)) :
    WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG
      ((oldRealFunction_smooth C hG t v).2.toLp (oldRealFunction C hG t v))≤
      ENNReal.ofReal t*(∫⁻q,ENNReal.ofReal (‖oldRealFunction C hG t v q‖^2) ∂OrbitSurface.area C.lift.group) :=
  rawWindow_original_mass_rayleigh C.lift.group hG t ht ⟨_,oldRealFunction_mem C hG t v⟩

lemma oldReal_original_energy_finite (t:ℝ) (ht:0 ≤ t) (v:realPartSpace (filledLowSpace C hG t)) :
    (∫⁻q,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group (oldRealFunction C hG t v)
      ((oldRealFunction_smooth C hG t v).1.of_le (by simp)) q) ∂OrbitSurface.area C.lift.group)<⊤ := by
  have hE:=lt_of_le_of_lt (rawWindow_rayleigh C.lift.group hG t ht
    ⟨_,oldRealFunction_mem C hG t v⟩) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  rw [actual_smooth_closed_energy_eq_surface_integral C.lift.group hG (oldRealFunction C hG t v)
    (oldRealFunction_smooth C hG t v)] at hE
  exact hE

/-- ALL vectors of the genuine full real form have SAME-geometry weak
H1 gradients supplied by the fixed genuinely linear masked maps. -/
theorem actual_low_real_form_h1 (root:FilledPoint C.lift.group) (t:ℝ) (ht:0 ≤ t)
    (v:realPartSpace (filledLowSpace C hG t)) :
    HasWeakH1Gradient (sourcePointed C root) (sourceGeometry C root).toConformalRealization
      v.val (lowDerivative C hG t (1,0) v) (lowDerivative C hG t (0,1) v) := by
  have hh:=masked_normal_h1 C root (oldRealFunction C hG t v)
    ((oldRealFunction_smooth C hG t v).1.of_le (by simp))
    (oldRealFunction_smooth C hG t v).2 (oldReal_original_energy_finite C hG t ht v)
  have he:(fun p=>(extendFunction C (oldRealFunction C hG t v) p).re)=v.val := by
    funext p
    rw [oldRealFunction_extension]
    rfl
  rw [he] at hh
  rw [lowDerivative_eq,lowDerivative_eq]
  exact hh

/-- No hLow, hConj, norm-injection or desired weak-Rayleigh field remains:
ALL vector weak energy is at most 18t times SAME modified physical mass. -/
theorem actual_low_real_form_rayleigh (root:FilledPoint C.lift.group) (t:ℝ) (ht:0 ≤ t)
    (hsmall:t ≤ 1/16) (v:realPartSpace (filledLowSpace C hG t)) :
    weakEnergy (sourcePointed C root) (sourceGeometry C root).toConformalRealization
      (lowDerivative C hG t (1,0) v) (lowDerivative C hG t (0,1) v)≤
      18*t*(∫p,(v.val p)^2 ∂(sourcePointed C root).measure) := by
  have hh:=actual_low_rayleigh_weak_bound C root hG (oldRealFunction C hG t v)
    (oldRealFunction_smooth C hG t v) (fun _=>rfl) t ht hsmall (oldReal_original_rayleigh C hG t ht v)
  simp only [oldRealFunction_extension,Complex.ofReal_re] at hh
  rw [lowDerivative_eq,lowDerivative_eq]
  exact hh
end WP.V5.Spectral.FilledLowSpace
