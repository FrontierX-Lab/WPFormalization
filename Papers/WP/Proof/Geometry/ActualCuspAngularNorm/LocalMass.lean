import Papers.WP.Proof.Geometry.ActualCuspAngularNorm.Outer

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.CuspAngularNorm
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspRadialEnergy
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- Actual local cusp mass is controlled by original mass in the ALL-cusp
core and original gradient in its actual outer buffer. The height identities
are literal coordinate normalizations, not norm/energy estimate fields. -/
theorem actual_local_cusp_mass_control (j:Fin C.atlas.count) (ei eo Y:ℝ)
    (hi:0<ei) (hiq:ei≤1/4) (ho:0<eo) (hoq:eo≤1/4) (hY:0<Y)
    (hinner:uniformHeight ei=Y) (houter:uniformHeight eo=Y/2)
    (f:ActualPDE.Surface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet):
    (∫⁻x in cuspRegion C.lift.group ei (C.atlas.generator j),ENNReal.ofReal (‖f x‖^2)
      ∂OrbitSurface.area C.lift.group) ≤
    8*(∫⁻x in cuspRegion C.lift.group eo (C.atlas.generator j),
      (uniformCore C ei hi).indicator (fun x=>ENNReal.ofReal (‖f x‖^2)) x
        ∂OrbitSurface.area C.lift.group)+
    8*(∫⁻x in cuspRegion C.lift.group eo (C.atlas.generator j),
      ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x)
        ∂OrbitSurface.area C.lift.group):=by
  let K:=uniformCore C ei hi
  let F:OrbitSurface C.lift.group→ℝ≥0∞:=fun x=>ENNReal.ofReal (‖f x‖^2)
  have hF:Measurable F:=((actual_complex_surface_continuous C.lift.group f hf).norm.pow 2).measurable.ennreal_ofReal
  have hK:MeasurableSet K:=(uniform_core_closed C ei hi).measurableSet
  have hFC:Measurable (K.indicator F):=hF.indicator hK
  let w:ℝ×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal (1/(Y+p.2)^2)
  let A:Set (ℝ×ℝ):=(Ico (0:ℝ) 1) ×ˢ Ioc (-Y/2) 0
  let O:Set (ℝ×ℝ):=(Ico (0:ℝ) 1) ×ˢ Ioi (-Y/2)
  have hI:parameterStrip ei Y=(Ico (0:ℝ) 1) ×ˢ Ioi (0:ℝ):=by
    ext p
    change (p.1∈Ico (0:ℝ) 1 ∧ uniformHeight ei<Y+p.2) ↔ _
    rw [hinner]
    simp only [mem_prod,mem_Ioi]
    constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1,by linarith⟩
  have hO:parameterStrip eo Y=O:=by
    ext p
    change (p.1∈Ico (0:ℝ) 1 ∧ uniformHeight eo<Y+p.2) ↔ _
    rw [houter]
    simp only [O,mem_prod,mem_Ioi]
    constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1,by linarith⟩
  have hAO:A⊆O:=fun p hp=>⟨hp.1,hp.2.1⟩
  have hmassA:(∫⁻p in A,w p*F (projectedPhysical C j Y p)) ≤
      ∫⁻x in cuspRegion C.lift.group eo (C.atlas.generator j),K.indicator F x
        ∂OrbitSurface.area C.lift.group:=by
    rw [actual_cusp_lintegral C j eo ho hoq Y _ hFC,hO]
    calc
      _ = ∫⁻p in A,w p*(K.indicator F (projectedPhysical C j Y p)):=by
        apply setLIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioc)
        intro p hp
        dsimp only
        rw [Set.indicator_of_mem (show projectedPhysical C j Y p∈K from physical_annulus_mem_core C j ei eo Y hi ho hoq hY hinner houter p hp)]
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono hAO le_rfl) le_rfl
  have henergyO:(∫⁻p in O,ENNReal.ofReal (‖positiveRadial C.lift.group f (C.atlas.scaling j) Y p‖^2)) ≤
      ∫⁻x in cuspRegion C.lift.group eo (C.atlas.generator j),
        ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x)
          ∂OrbitSurface.area C.lift.group:=by
    rw [←hO]
    calc
      _ = ∫⁻p in parameterStrip eo Y,
          ENNReal.ofReal (‖radialDerivative C.lift.group f (C.atlas.scaling j) Y p‖^2):=by
        apply setLIntegral_congr_fun (parameterStrip_measurable eo Y)
        intro p hp
        dsimp only
        rw [positiveRadial_eq C.lift.group f (C.atlas.scaling j) Y p
          ((uniform_height_pos eo ho).trans hp.2)]
      _ ≤ _ := actual_cusp_radial_energy_bound C j eo ho hoq Y f hf
  have hh:=actual_angular_mass_outer C.lift.group f (C.atlas.scaling j) Y hY hf
  rw [actual_cusp_lintegral C j ei hi hiq Y F hF,hI]
  apply hh.trans
  gcongr
  exact hmassA

end WP.V5.Spectral.CuspAngularNorm
