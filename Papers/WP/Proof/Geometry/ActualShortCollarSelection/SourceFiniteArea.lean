import Papers.WP.Proof.Geometry.ActualUniformCusps.Bands
import Papers.WP.Proof.Geometry.ActualCuspArea

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ShortCollarSelection
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.UniformCusps Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- Actual finite area is itself derived from the SAME source compact
core and the finitely many genuine primitive cusp tails. No independent
finite-area/finite-short-spectrum field is added to the source. -/
theorem source_actual_area_finite:OrbitSurface.area C.lift.group univ≠⊤:=by
  let e:ℝ:=1/8
  have he:0<e:=by norm_num [e]
  have hes:e≤1/4:=by norm_num [e]
  have hcore:OrbitSurface.area C.lift.group (uniformCore C e he)≠⊤:=
    (uniform_core_compact C e he).measure_lt_top.ne
  have htail:∀j:Fin C.atlas.count,
      OrbitSurface.area C.lift.group (range (uniformTail C j e he))<⊤:=by
    intro j
    rw [uniform_tail_range]
    exact lt_top_iff_ne_top.mpr (projected_parabolic_horoball_area_finite C.lift.group
      (C.atlas.generator j) (generator_primitive C j).1 (generator_abs_trace C j)
      (generator_primitive C j).2 e he hes)
  have hcomp:OrbitSurface.area C.lift.group (uniformCore C e he)ᶜ≠⊤:=by
    rw [uniformCore,compl_compl]
    apply ne_of_lt
    exact lt_of_le_of_lt (measure_iUnion_fintype_le _ _) (ENNReal.sum_lt_top.mpr (fun j _=>htail j))
  rw [←measure_add_measure_compl (uniform_core_closed C e he).measurableSet]
  exact ENNReal.add_ne_top.mpr ⟨hcore,hcomp⟩
end WP.V5.Spectral.ShortCollarSelection
