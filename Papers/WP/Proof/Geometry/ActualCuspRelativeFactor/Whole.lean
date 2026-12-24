import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.Global
import Papers.WP.Proof.Geometry.ActualGlobalCollarFactor.Area

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.CuspRelative
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.ModifiedArea
open WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Manifold
variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

lemma capFactor_eq_one_on_collar (c : Classes.Primitive C.lift.group)
    (hc : c ∈ sourceShortClasses C) (q : OrbitSurface C.lift.group)
    (hq : q ∈ classBufferedRegion C.lift.group c) : capFactor C q = 1 := by
  apply capFactor_eq_one C q
  intro j hj
  have hd := actual_short_buffer_cusp_disjoint C.lift.group c
    ((mem_allShortClasses C.lift.group (source_actual_area_finite C) c).mp hc)
    (C.atlas.generator j) (generator_abs_trace C j) (generator_primitive C j).1
    normInnerCut (normInnerCut_le_outer.trans (by norm_num))
  exact Set.disjoint_left.mp hd hq hj

/-- The actual SAME-point full cap-plus-collar relative tensor on the
original open surface. The two factors are constructed, not fields. -/
def oldModifiedFactor (q : OrbitSurface C.lift.group) : ℝ :=
  capFactor C q * GlobalCollarFactor.globalFactor C q

lemma oldModifiedFactor_positive (q : OrbitSurface C.lift.group) : 0 < oldModifiedFactor C q :=
  mul_pos (capFactor_positive C q) (GlobalCollarFactor.globalFactor_positive C q)

lemma oldModifiedFactor_smooth :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) (⊤:ℕ∞) (oldModifiedFactor C) :=
  (capFactor_smooth C).mul (GlobalCollarFactor.globalFactor_smooth C)

/-- True geometric disjointness eliminates the product's cross term;
there is no presumed independence of separate cap/collar data. -/
lemma oldModifiedFactor_eq_sum (q : OrbitSurface C.lift.group) :
    oldModifiedFactor C q = capFactor C q + (GlobalCollarFactor.globalFactor C q-1) := by
  classical
  by_cases hq : ∃c ∈ sourceShortClasses C, q ∈ classBufferedRegion C.lift.group c
  · obtain ⟨c,hc,hbuf⟩ := hq
    rw [oldModifiedFactor,capFactor_eq_one_on_collar C c hc q hbuf]
    ring
  · have hout : ∀c ∈ sourceShortClasses C, q ∉ classBufferedRegion C.lift.group c :=
      fun c hc hbuf => hq ⟨c,hc,hbuf⟩
    rw [oldModifiedFactor,GlobalCollarFactor.globalFactor_eq_one_outside C q hout]
    ring

/-- The EXISTING complete original modifiedOldMeasure is exactly the
original actual quotient area times the constructed positive C-infinity
cap-plus-collar factor. All cusp labels and ALL original short classes
occur, on arbitrary source genus and with empty catalogues retained. -/
theorem modified_old_measure_eq_smooth_density :
    modifiedOldMeasure C = (OrbitSurface.area C.lift.group).withDensity
      (fun q => ENNReal.ofReal (oldModifiedFactor C q)) := by
  rw [modifiedOldMeasure,regularized_measure_eq_cap_density C,
    GlobalCollarFactor.selected_added_measure_eq_global_density C,
    ←withDensity_add_left (capFactor_smooth C).continuous.measurable.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards with q
  rw [oldModifiedFactor_eq_sum C q,ENNReal.ofReal_add (capFactor_positive C q).le
    (sub_nonneg.mpr (GlobalCollarFactor.globalFactor_ge_one C q))]
  rfl
end WP.V5.Spectral.CuspRelative
