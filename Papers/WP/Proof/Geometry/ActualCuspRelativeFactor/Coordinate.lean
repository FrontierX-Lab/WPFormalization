import Papers.WP.Proof.Geometry.ActualUniformCusps.Tails
import Papers.WP.Proof.Geometry.ActualCuspAngularNorm.FixedCuts
import Papers.WP.Proof.Geometry.NormalSourceCuspFilling.Labels
import Papers.WP.Proof.Geometry.FiniteDeepCuspBoundary

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.CuspRelative
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.CuspAngularNorm
open WP.V5.Task2.CriticalMoving Set
open scoped UpperHalfPlane MatrixGroups
variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

abbrev outerCut : ℝ := 1/4
lemma outerCut_pos : (0:ℝ) < outerCut := by norm_num

abbrev outerRegion (j : Fin C.atlas.count) : Set (OrbitSurface C.lift.group) :=
  range (uniformTail C j outerCut outerCut_pos)

/-- Original source height/period coordinate, using its proved COMPLETE
quarter cusp image. Its genuine height uniqueness is proved below. -/
def outerCoordinate (j : Fin C.atlas.count) (q : OrbitSurface C.lift.group)
    (hq : q ∈ outerRegion C j) : Cusps.Cylinder (uniformHeight outerCut) := Classical.choose hq

lemma outerCoordinate_spec (j : Fin C.atlas.count) (q : OrbitSurface C.lift.group)
    (hq : q ∈ outerRegion C j) :
    uniformTail C j outerCut outerCut_pos (outerCoordinate C j q hq) = q := Classical.choose_spec hq

/-- The literal original positive physical point, before angular reduction. -/
def heightPoint (j : Fin C.atlas.count) (theta : ℝ) (y : {y : ℝ // 0 < y}) : OrbitSurface C.lift.group :=
  OrbitSurface.projection C.lift.group (C.atlas.scaling j • Cusps.upperPoint theta y)

lemma reduced_heightPoint (j : Fin C.atlas.count) (theta : ℝ) (y : {y : ℝ // 0 < y})
    (hy : uniformHeight outerCut < y.val) :
    uniformTail C j outerCut outerCut_pos ⟨(Int.fract theta,y.val),
      ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,hy⟩ = heightPoint C j theta y := by
  have hp : Function.Periodic (fun t : ℝ => Cusps.horocyclePoint C.lift.group (C.atlas.scaling j) t y) 1 :=
    fun t => C.atlas.periodOne j t y
  simpa only [uniformTail,tailLift,heightPoint,Cusps.horocyclePoint,Int.fract,mul_one] using
    hp.sub_int_mul_eq (x:=theta) (Int.floor theta)

lemma heightPoint_mem_outer (j : Fin C.atlas.count) (theta : ℝ) (y : {y : ℝ // 0 < y})
    (hy : uniformHeight outerCut < y.val) : heightPoint C j theta y ∈ outerRegion C j :=
  ⟨_,reduced_heightPoint C j theta y hy⟩

lemma outerCoordinate_height_point (j : Fin C.atlas.count) (theta : ℝ) (y : {y : ℝ // 0 < y})
    (hy : uniformHeight outerCut < y.val) (hq : heightPoint C j theta y ∈ outerRegion C j) :
    (outerCoordinate C j _ hq).val.2 = y.val := by
  have he := uniform_tail_injective C j outerCut outerCut_pos le_rfl
    ((outerCoordinate_spec C j _ hq).trans (reduced_heightPoint C j theta y hy).symm)
  exact congrArg (fun p : Cusps.Cylinder (uniformHeight outerCut) => p.val.2) he

/-- Exact original deeper closed tail lies in the protected quarter cusp.
This uses the actual cusp CLASS dictionary, not only the number of labels. -/
lemma closed_inner_subset_outer (j : Fin C.atlas.count) :
    closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j)) ⊆ outerRegion C j := by
  dsimp only [outerRegion]
  rw [uniform_tail_range,←sourceCuspEquiv_region C j normInnerCut,←sourceCuspEquiv_region C j outerCut]
  exact closure_cuspClassRegionAt_subset_quarter C.lift.group normInnerCut normInnerCut_pos
    (normInnerCut_le_outer.trans_lt (by norm_num)) (sourceCuspEquiv C j)
end WP.V5.Spectral.CuspRelative
