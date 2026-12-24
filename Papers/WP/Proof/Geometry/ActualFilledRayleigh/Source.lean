import Papers.WP.Proof.Geometry.ActualFilledRayleigh.Norm

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledRayleigh
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ModifiedL2 WP.V5.Spectral.FilledWeightArea
open WP.V5.Spectral.FilledLocalH1 WP.V5.Spectral.FilledLinearH1
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.NormalWeakH1 WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- Quantitative actual Step2 transport for a REAL vector of the original
closed low space: the original Rayleigh bound s becomes 18s for the SAME
weak-H1 function on the actual modified geometry. Realness is the literal
fixed-real-form property, not a false claim of Re/Im orthogonality. -/
theorem actual_low_rayleigh_weak_bound (root:FilledPoint C.lift.group)
    (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
    (f:ActualPDE.Surface C.lift.group→ℂ) (hf:ActualPDE.IsSmoothSquareIntegrable C.lift.group f)
    (hreal:∀q,(f q).im=0) (s:ℝ) (hs : 0 ≤ s) (hs16 : s ≤ 1 / 16)
    (hLow:WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.2.toLp f)≤
      ENNReal.ofReal s*(∫⁻q,ENNReal.ofReal (‖f q‖^2) ∂OrbitSurface.area C.lift.group)) :
    weakEnergy (sourcePointed C root) (sourceGeometry C root).toConformalRealization
      (maskedFamily C f (1,0)) (maskedFamily C f (0,1)) ≤
      18*s*(∫p,(extendFunction C f p).re^2 ∂(sourcePointed C root).measure) := by
  let a:ℝ≥0∞:=∫⁻q,ENNReal.ofReal (‖f q‖^2) ∂OrbitSurface.area C.lift.group
  let b:ℝ≥0∞:=∫⁻p,ENNReal.ofReal (‖extendFunction C f p‖^2) ∂filledModifiedMeasure C
  let e:ℝ≥0∞:=WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.2.toLp f)
  have hAInt:Integrable (fun q=>‖f q‖^2) (OrbitSurface.area C.lift.group):=
    (memLp_two_iff_integrable_sq_norm hf.2.aestronglyMeasurable).mp hf.2
  have ha:a≠⊤:=((hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (fun _=>sq_nonneg _))).mp hAInt.hasFiniteIntegral).ne
  have hEFin:e<⊤:=lt_of_le_of_lt hLow
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha.lt_top)
  have hForm:=actual_smooth_closed_energy_eq_surface_integral C.lift.group hG f hf
  have hC1:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet:=hf.1.of_le (by simp)
  have hOldFin:(∫⁻q,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hC1 q)
      ∂OrbitSurface.area C.lift.group)<⊤:=by rw [←hForm];exact hEFin
  have hW:=actual_masked_weak_energy_le_old C root f hC1 hf.2 hOldFin
  rw [←hForm] at hW
  have hN:a≤18*b:=actual_low_rayleigh_norm_bound C hG f hf s hs hs16 hLow
  have hFinal:ENNReal.ofReal (weakEnergy (sourcePointed C root) (sourceGeometry C root).toConformalRealization
      (maskedFamily C f (1,0)) (maskedFamily C f (0,1)))≤ENNReal.ofReal (18*s)*b := by
    calc
      _ ≤ e:=hW
      _ ≤ ENNReal.ofReal s*a:=hLow
      _ ≤ ENNReal.ofReal s*(18*b):=by gcongr
      _ = _:=by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤18)]
        norm_num
        ac_rfl
  have hB:=original_filled_memLp_modified C f hf.2
  have hMass:Integrable (fun p=>(extendFunction C f p).re^2) (filledModifiedMeasure C):=hB.re.integrable_sq
  have him:∀p:FilledPoint C.lift.group,(extendFunction C f p).im=0 := by
    intro p
    cases p with
    | inl q =>
      change (extendFunction C f (oldPoint C.lift.group q)).im=0
      rw [extendFunction_old]
      exact hreal q
    | inr c =>
      change (extendFunction C f (newPoint C.lift.group c)).im=0
      rw [extend_new_zero]
      rfl
  have hBEq:b=ENNReal.ofReal (∫p,(extendFunction C f p).re^2 ∂filledModifiedMeasure C) := by
    rw [ofReal_integral_eq_lintegral_ofReal hMass
      (Filter.Eventually.of_forall (fun _=>sq_nonneg _))]
    apply lintegral_congr
    intro p
    congr 1
    rw [Complex.sq_norm,Complex.normSq_apply,him p,zero_mul,add_zero,pow_two]
  have hb:b≠⊤:=by rw [hBEq];exact ENNReal.ofReal_ne_top
  have hR:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb) hFinal
  rw [ENNReal.toReal_ofReal (weak_energy_nonneg _ _ _ _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hs),hBEq,
    ENNReal.toReal_ofReal (integral_nonneg (fun _=>sq_nonneg _))] at hR
  change _≤18*s*(∫p,(extendFunction C f p).re^2 ∂areaMeasure (actualWeight C))
  rw [actual_weight_area_eq_modified_measure C]
  exact hR
end WP.V5.Spectral.FilledRayleigh
