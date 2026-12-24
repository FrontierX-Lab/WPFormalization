import Papers.WP.Proof.Geometry.ActualFilledCuspMeasure.Volume

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FilledCuspMeasure
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.UniformCusps
open WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- The ALL-label old cusp area decomposition, used as an exact measure
identity, not merely an expected total area or a numerical cusp count. -/
lemma source_cusp_sum_measure (e:ℝ) (he:0<e) (heq:e≤1/4):
    (∑j:Fin C.atlas.count,(OrbitSurface.area C.lift.group).restrict
      (cuspRegion C.lift.group e (C.atlas.generator j)))=
    (OrbitSurface.area C.lift.group).restrict (uniformCore C e he)ᶜ:=by
  unfold uniformCore
  rw [compl_compl,Measure.restrict_iUnion
    (fun i j hij=>uniform_tails_disjoint C e he heq i j hij)
    (fun j=>(uniform_tail_range_open C j e he).measurableSet),Measure.sum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  rw [uniform_tail_range]

/-- The actual new cusp measure does not inflate original area anywhere.
The complete original core remains, so this is not a toy measure collapse. -/
theorem regularizedMeasure_le_original (e:ℝ) (he:0<e) (heq:e≤1/4):
    regularizedMeasure C e he≤OrbitSurface.area C.lift.group:=by
  have hh:(∑j:Fin C.atlas.count,cuspMeasure C j e)≤
      ∑j:Fin C.atlas.count,(OrbitSurface.area C.lift.group).restrict
        (cuspRegion C.lift.group e (C.atlas.generator j)):=
    Finset.sum_le_sum (fun j _=>cuspMeasure_le_original C j e he heq)
  have hsum:=add_le_add (le_refl ((OrbitSurface.area C.lift.group).restrict (uniformCore C e he))) hh
  rw [source_cusp_sum_measure C e he heq,
    Measure.restrict_add_restrict_compl (uniform_core_closed C e he).measurableSet] at hsum
  exact hsum

/-- Genuine old L2 functions remain square-integrable for the explicit new
cusp density, internally from measure domination; no new integrability field. -/
theorem regularized_memLp (e:ℝ) (he:0<e) (heq:e≤1/4)
    (f:OrbitSurface C.lift.group→ℂ) (hf:MemLp f 2 (OrbitSurface.area C.lift.group)):
    MemLp f 2 (regularizedMeasure C e he):=
  hf.mono_measure (regularizedMeasure_le_original C e he heq)

end WP.V5.Spectral.FilledCuspMeasure
