import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginStrictTreeSection
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Area

/-! The original origin section is a fundamental domain and carries the
literal original full hyperbolic area with its original normalization. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups Pointwise ENNReal

namespace WP.V5.Brownian.BC
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Stage1.CuspFourier
open WP.V5.Brownian.BC.Geometry Common

/-- The selected nearest-origin lifts form a fundamental domain for the
entire original deck group, not merely for the cusp powers. -/
theorem originSectionRegion_isFundamentalDomain (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P : SL(2, ℝ)) (p : Γ) (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) :
    IsFundamentalDomain Γ (originSectionRegion Γ P) (volume : Measure ℍ) := by
  refine IsFundamentalDomain.mk' (measurableSet_originSectionRegion Γ P).nullMeasurableSet ?_
  intro z
  obtain ⟨a,ha⟩ := exists_originSectionRegion_lift Γ P p hp hForm z
  refine ⟨a,ha,?_⟩
  intro b hb
  apply IsCancelSMul.right_cancel b a z
  apply originSectionRegion_injOn Γ P hb ha
  rw [WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul,
    WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul]

/-- The volume of the literal nearest-origin domain pushes to the
physical area of the original native PSL quotient. -/
theorem originSectionRegion_map_area {Γ : SurfaceGroup} (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (P : SL(2, ℝ)) (p : l.group) (hp : p ∈ primitiveParabolics l.group)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) :
    ((volume : Measure ℍ).restrict (originSectionRegion l.group P)).map (projection Γ) = area Γ := by
  have hFund := originSectionRegion_isFundamentalDomain l.group P p hp hForm
  have hMP := WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving Γ l
  rw [← hMP.map_eq, WP.Geometry.HyperbolicModel.OrbitSurface.area_eq_map_restrict l.group hFund,
    Measure.map_map (liftForward_measurable Γ l)
      (WP.Geometry.HyperbolicModel.OrbitSurface.measurable_projection l.group)]
  rfl

/-- The physical normalized area under the actual origin-cusp lift is
the Poincaré area restricted to that same domain and divided by the
actual area of the original quotient. -/
theorem originCuspSection_map_areaRootLaw {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (j : Fin n) :
    (Representation.areaRootLaw Γ).map (originCuspSection C j) =
      (area Γ univ)⁻¹ • (volume : Measure ℍ).restrict
        (originSectionRegion C.lift.group (C.atlas.scaling (C.labels j))) := by
  let : DiscreteTopology C.lift.group := C.discrete
  let : IsCancelSMul C.lift.group ℍ := C.free
  let X := originSectionRegion C.lift.group (C.atlas.scaling (C.labels j))
  let V : Measure ℍ := volume.restrict X
  have hArea : area Γ = V.map (projection Γ) :=
    (originSectionRegion_map_area C.lift (C.atlas.scaling (C.labels j))
      (C.atlas.generator (C.labels j))
      (atlas_generator_primitive C.lift.group C.atlas (C.labels j))
      (atlas_generator_signed_frame C.lift.group C.atlas (C.labels j))).symm
  have hMap : (area Γ).map (originCuspSection C j) = V := by
    rw [hArea, Measure.map_map (measurable_originCuspSection C j) (measurable_projection Γ)]
    calc
      _ = V.map id := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem (measurableSet_originSectionRegion C.lift.group
          (C.atlas.scaling (C.labels j)))] with z hz
        exact originCuspSection_eq_of_mem C j hz
      _ = V := Measure.map_id
  rw [Representation.areaRootLaw, Measure.map_smul _ (measurable_originCuspSection C j).aemeasurable, hMap]

/-- The developed area sample and its original physical point have the
same joint law as the original root and its canonical origin lift. -/
theorem originCuspSection_joint_root_area {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (j : Fin n) :
    (Representation.areaRootLaw Γ).map (fun q => (q,originCuspSection C j q)) =
      (((area Γ univ)⁻¹ • (volume : Measure ℍ).restrict
        (originSectionRegion C.lift.group (C.atlas.scaling (C.labels j)))) :
        Measure ℍ).map (fun z => (projection Γ z,z)) := by
  have hf : Measurable (fun z : ℍ => (projection Γ z,z)) :=
    (measurable_projection Γ).prodMk measurable_id
  rw [← originCuspSection_map_areaRootLaw C j,
    Measure.map_map hf (measurable_originCuspSection C j)]
  congr 1
  funext q
  exact Prod.ext (projection_originCuspSection C j q).symm rfl

end WP.V5.Brownian.BC
