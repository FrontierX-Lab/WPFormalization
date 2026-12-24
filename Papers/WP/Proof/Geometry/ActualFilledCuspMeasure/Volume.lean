import Papers.WP.Proof.Geometry.ActualCuspAngularNorm.FixedCuts
import Papers.WP.Proof.Geometry.ActualCuspDisk.ActualChart

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FilledCuspMeasure
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspDisk
open WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- The actual physical fixed-disk density, with the original angular
period one and original half-open cusp chart. -/
def cuspParameterMeasure (e:ℝ):Measure (ℝ×ℝ):=
  (volume.withDensity (fun p:ℝ×ℝ=>ENNReal.ofReal ((WP.V5.Spectral.CuspDisk.density (2*Real.sinh e) p.2)^2))).restrict
    (parameterStrip e (uniformHeight e))

/-- Genuine new cusp measure on the ORIGINAL quotient, not a chosen model
or a volume bound field. -/
def cuspMeasure (j:Fin C.atlas.count) (e:ℝ):Measure (OrbitSurface C.lift.group):=
  Measure.map (projectedPhysical C j (uniformHeight e)) (cuspParameterMeasure e)

/-- The core remains exactly old. Every complete original cusp is replaced
by its literal smooth-disk density; all labels are retained, including zero. -/
def regularizedMeasure (e:ℝ) (he:0<e):Measure (OrbitSurface C.lift.group):=
  (OrbitSurface.area C.lift.group).restrict (uniformCore C e he)+∑j:Fin C.atlas.count,cuspMeasure C j e

lemma cuspParameterMeasure_le_old (e:ℝ) (he:0<e) (heq:e≤1/4):
    cuspParameterMeasure e≤(parameterArea (uniformHeight e)).restrict
      (parameterStrip e (uniformHeight e)):=by
  have hs:=parameterStrip_measurable e (uniformHeight e)
  unfold cuspParameterMeasure parameterArea
  rw [restrict_withDensity hs,restrict_withDensity hs]
  apply withDensity_mono
  filter_upwards [self_mem_ae_restrict hs] with p hp
  apply ENNReal.ofReal_le_ofReal
  have hup:0≤p.2:=by have hh:=hp.2;linarith
  have hb:0<2*Real.sinh e:=by positivity [Real.sinh_pos_iff.mpr he]
  have hbound:=density_square_le_old hb (source_cusp_circumference_small e heq) hup
  rw [←physical_density_circumference (2*Real.sinh e) p.2 hb.ne'] at hbound
  exact hbound

/-- The complete new cusp measure is dominated by the SAME actual old
cusp area, proved from its explicit density and genuine source MP theorem. -/
theorem cuspMeasure_le_original (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (heq:e≤1/4):
    cuspMeasure C j e ≤
      (OrbitSurface.area C.lift.group).restrict (cuspRegion C.lift.group e (C.atlas.generator j)):=by
  have hh:=Measure.map_mono (cuspParameterMeasure_le_old e he heq)
    (projectedPhysical_measurable C j (uniformHeight e))
  rw [(physical_cusp_measurePreserving C j e he heq (uniformHeight e)).map_eq] at hh
  exact hh

/-- New measure dominates original mass on the entire fixed core. -/
theorem core_measure_le_regularized (e:ℝ) (he:0<e):
    (OrbitSurface.area C.lift.group).restrict (uniformCore C e he) ≤ regularizedMeasure C e he:=by
  exact le_add_of_nonneg_right bot_le

end WP.V5.Spectral.FilledCuspMeasure
