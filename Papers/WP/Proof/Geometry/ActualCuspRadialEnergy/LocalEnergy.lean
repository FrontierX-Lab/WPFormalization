import Papers.WP.Proof.Geometry.ActualCuspRadialEnergy.Pointwise

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspRadialEnergy
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.UniformCusps
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- Local radial energy in the SAME physical cusp is bounded by the existing
original local gradient integral. The outer cutoff and affine origin are
arbitrary; no finite-energy, slice-integrability or norm field is requested. -/
theorem actual_cusp_radial_energy_bound (j:Fin C.atlas.count) (e:ℝ)
    (he:0<e) (hes:e≤1/4) (Y:ℝ) (f:ActualPDE.Surface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f)
      UpperHalfPlane.upperHalfPlaneSet):
    (∫⁻p in parameterStrip e Y,
      ENNReal.ofReal (‖radialDerivative C.lift.group f (C.atlas.scaling j) Y p‖^2)) ≤
    ∫⁻x in cuspRegion C.lift.group e (C.atlas.generator j),
      ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x)
        ∂OrbitSurface.area C.lift.group := by
  rw [actual_cusp_lintegral C j e he hes Y _
    ((continuous_complexSurfaceGradientDensity C.lift.group f hf).measurable.ennreal_ofReal)]
  apply setLIntegral_mono' (parameterStrip_measurable e Y)
  intro p hp
  rw [←ENNReal.ofReal_mul (by positivity : 0≤1/(Y+p.2)^2)]
  apply ENNReal.ofReal_le_ofReal
  exact radial_energy_le_gradient C.lift.group f (C.atlas.scaling j) Y p
    ((uniform_height_pos e he).trans hp.2) hf

/-- All ORIGINAL cusp labels are retained. Their disjointness is proved by
the primitive Margulis/peripheral dictionary, so the energy is counted once. -/
theorem all_cusps_radial_energy_bound (e:ℝ) (he:0<e) (hes:e≤1/4)
    (Y:ℝ) (f:ActualPDE.Surface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f)
      UpperHalfPlane.upperHalfPlaneSet):
    (∑j:Fin C.atlas.count,∫⁻p in parameterStrip e Y,
      ENNReal.ofReal (‖radialDerivative C.lift.group f (C.atlas.scaling j) Y p‖^2)) ≤
    ∫⁻x, ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x)
      ∂OrbitSurface.area C.lift.group := by
  have hm:∀j:Fin C.atlas.count,MeasurableSet (cuspRegion C.lift.group e (C.atlas.generator j)):=by
    intro j
    rw [←uniform_tail_range C j e he]
    exact (uniform_tail_range_open C j e he).measurableSet
  have hd:Pairwise (fun i j:Fin C.atlas.count=>Disjoint
      (cuspRegion C.lift.group e (C.atlas.generator i))
      (cuspRegion C.lift.group e (C.atlas.generator j))):=by
    intro i j hij
    rw [←uniform_tail_range C i e he,←uniform_tail_range C j e he]
    exact uniform_tails_disjoint C e he hes i j hij
  calc
    _ ≤ ∑j:Fin C.atlas.count,∫⁻x in cuspRegion C.lift.group e (C.atlas.generator j),
        ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x)
          ∂OrbitSurface.area C.lift.group :=
      Finset.sum_le_sum (fun j _=>actual_cusp_radial_energy_bound C j e he hes Y f hf)
    _ = ∫⁻x in ⋃j:Fin C.atlas.count,cuspRegion C.lift.group e (C.atlas.generator j),
        ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf x)
          ∂OrbitSurface.area C.lift.group := by
      rw [lintegral_iUnion hm hd,tsum_fintype]
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

end WP.V5.Spectral.CuspRadialEnergy
