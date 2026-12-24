import Papers.WP.Proof.Geometry.ActualFilledRayleigh.Energy
import Papers.WP.Proof.Geometry.ActualModifiedArea.PositiveArea

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledRayleigh
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ModifiedL2
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

private lemma original_mass_ne_top {α:Type*} [MeasurableSpace α] (μ:Measure α)
    (f:α→ℂ) (hf:MemLp f 2 μ) : (∫⁻q,ENNReal.ofReal (‖f q‖^2) ∂μ)≠⊤ := by
  have hI:Integrable (fun q=>‖f q‖^2) μ:=(memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  exact ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun _=>sq_nonneg _))).mp hI.hasFiniteIntegral).ne

/-- The original quantitative source norm estimate yields an actual
uniform factor18 on EVERY low-Rayleigh vector. The original closed energy,
original L2 mass and actual modified mass are retained, not replaced by
fields; the hypothesis is the literal low-space Rayleigh condition. -/
theorem actual_low_rayleigh_norm_bound
    (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
    (f:ActualPDE.Surface C.lift.group→ℂ) (hf:ActualPDE.IsSmoothSquareIntegrable C.lift.group f)
    (s:ℝ) (hs : 0 ≤ s) (hs16 : s ≤ 1 / 16)
    (hLow:WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.2.toLp f)≤
      ENNReal.ofReal s*(∫⁻q,ENNReal.ofReal (‖f q‖^2) ∂OrbitSurface.area C.lift.group)) :
    (∫⁻q,ENNReal.ofReal (‖f q‖^2) ∂OrbitSurface.area C.lift.group)≤
      18*(∫⁻p,ENNReal.ofReal (‖extendFunction C f p‖^2) ∂filledModifiedMeasure C) := by
  let a:ℝ≥0∞:=∫⁻q,ENNReal.ofReal (‖f q‖^2) ∂OrbitSurface.area C.lift.group
  let b:ℝ≥0∞:=∫⁻p,ENNReal.ofReal (‖extendFunction C f p‖^2) ∂filledModifiedMeasure C
  let e:ℝ≥0∞:=WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.2.toLp f)
  have ha:a≠⊤:=original_mass_ne_top _ f hf.2
  have hb:b≠⊤:=original_mass_ne_top _ _ (original_filled_memLp_modified C f hf.2)
  have hL:e≤ENNReal.ofReal s*a:=hLow
  have he:e≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha) hL
  have hN:a≤9*b+8*e:=actual_modified_norm_control C hG f hf
  have h9b:9*b≠⊤:=ENNReal.mul_ne_top (by norm_num) hb
  have h8e:8*e≠⊤:=ENNReal.mul_ne_top (by norm_num) he
  have hNR:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h9b,h8e⟩) hN
  rw [ENNReal.toReal_add h9b h8e,ENNReal.toReal_mul,ENNReal.toReal_mul] at hNR
  norm_num at hNR
  have hER:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha) hL
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hs] at hER
  have hsA:8*s*a.toReal≤(1/2:ℝ)*a.toReal:=
    mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
  apply (ENNReal.toReal_le_toReal ha (ENNReal.mul_ne_top (by norm_num) hb)).mp
  rw [ENNReal.toReal_mul]
  norm_num
  nlinarith
end WP.V5.Spectral.FilledRayleigh
