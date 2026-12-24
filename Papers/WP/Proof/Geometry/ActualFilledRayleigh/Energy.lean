import Papers.WP.Proof.Geometry.ActualFilledLinearH1.Source

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledRayleigh
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledGradient WP.V5.Spectral.FilledLocalH1 WP.V5.Spectral.FilledLinearH1
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.NormalWeakH1 WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- The SAME actual weak energy of the linear masked representative is
bounded by the OLD full complex Dirichlet energy, with coefficient ONE.
No energy estimate is a result field or prior input. -/
theorem actual_masked_weak_energy_le_old (root:FilledPoint C.lift.group)
    (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
    (hL2:MemLp f 2 (OrbitSurface.area C.lift.group))
    (hE:(∫⁻q,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf q)
      ∂OrbitSurface.area C.lift.group)<⊤) :
    ENNReal.ofReal (weakEnergy (sourcePointed C root) (sourceGeometry C root).toConformalRealization
      (maskedFamily C f (1,0)) (maskedFamily C f (0,1))) ≤
      ∫⁻q,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf q)
        ∂OrbitSurface.area C.lift.group := by
  have hH:=masked_normal_h1 C root f hf hL2 hE
  have hI:=weak_energy_integrable _ _ _ _ _ hH
  have hx:weakComponent (sourcePointed C root) (sourceGeometry C root).toConformalRealization (maskedFamily C f (1,0)) =ᵐ[(sourcePointed C root).measure]
      fun p=>(filledComponent C (extendFunction C f) 1 p).re :=
    (masked_component_eq_ae C root f (1,0)).trans
      (Filter.Eventually.of_forall (fun p=>(real_component_eq C root f p).1))
  have hy:weakComponent (sourcePointed C root) (sourceGeometry C root).toConformalRealization (maskedFamily C f (0,1)) =ᵐ[(sourcePointed C root).measure]
      fun p=>(filledComponent C (extendFunction C f) Complex.I p).re :=
    (masked_component_eq_ae C root f (0,1)).trans
      (Filter.Eventually.of_forall (fun p=>(real_component_eq C root f p).2))
  rw [weakEnergy,ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall (fun _=>add_nonneg (sq_nonneg _) (sq_nonneg _)))]
  rw [←actual_filled_dirichlet_energy C f hf]
  apply le_trans (le_of_eq (lintegral_congr_ae (hx.mono fun p hp=>by
    exact congrArg ENNReal.ofReal (congrArg (fun r:ℝ=>r^2+
      (weakComponent (sourcePointed C root) (sourceGeometry C root).toConformalRealization (maskedFamily C f (0,1)) p)^2) hp))))
  apply le_trans (le_of_eq (lintegral_congr_ae (hy.mono fun p hp=>by
    exact congrArg ENNReal.ofReal (congrArg (fun r:ℝ=>
      (filledComponent C (extendFunction C f) 1 p).re^2+r^2) hp))))
  apply lintegral_mono
  intro p
  apply ENNReal.ofReal_le_ofReal
  rw [←filled_component_energy C (extendFunction C f) p]
  have h1:=Complex.re_sq_le_normSq (filledComponent C (extendFunction C f) 1 p)
  have h2:=Complex.re_sq_le_normSq (filledComponent C (extendFunction C f) Complex.I p)
  rw [Complex.normSq_eq_norm_sq] at h1 h2
  nlinarith
end WP.V5.Spectral.FilledRayleigh
