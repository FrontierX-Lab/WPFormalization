import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.LocallyFinite
import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.Whole
import Papers.WP.Proof.Geometry.NormalSourceCuspFilling.Labels

/-! The arbitrary-area formula is the original finite cap and collar
modification on every point with its original labels. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.Spectral.CuspRelative
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.Representation (SurfaceGroup)
open WP.V5.Local.WPSource WP.V5.Spectral.SourceCuspFilling
open WP.V5.Spectral.UniformCusps WP.V5.Task2.CriticalMoving

variable {G : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry G n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

theorem classCapFactor_eq_relativeFactor (j : Fin C.atlas.count) (x : OrbitSurface C.lift.group) :
    classCapFactor C.lift.group (sourceCuspEquiv C j) x = relativeFactor C j x := by
  classical
  let c := sourceCuspEquiv C j
  have hClass : cuspClassRegionAt C.lift.group (1/4) c =
      cuspRegion C.lift.group (1/4) (C.atlas.generator j) := sourceCuspEquiv_region C j _
  have hOuter : cuspClassRegionAt C.lift.group (1/4) c = outerRegion C j :=
    hClass.trans (uniform_tail_range C j outerCut outerCut_pos).symm
  by_cases hx : x ∈ outerRegion C j
  · let p := outerCoordinate C j x hx
    let z := tailLift C j outerCut outerCut_pos p
    have hz : z ∈ displacementRegion (C.atlas.generator j) (1/4) :=
      tail_lift_mem_region C j outerCut outerCut_pos p
    have hX : OrbitSurface.projection C.lift.group z = x := outerCoordinate_spec C j x hx
    have ho : OrbitSurface.projection C.lift.group z ∈ cuspClassRegionAt C.lift.group (1/4) c :=
      hX.symm ▸ (hOuter.symm ▸ hx)
    have hP : C.atlas.generator j ∈ primitiveParabolics C.lift.group :=
      ⟨(generator_primitive C j).1,generator_abs_trace C j,(generator_primitive C j).2⟩
    have hH := groupCuspHeight_of_primitive C.lift.group c (C.atlas.generator j) hP hClass z hz ho
    rw [normalized_height_of_parabolic_displacement (C.atlas.scaling j) (C.atlas.generator j) 1
      one_ne_zero (generator_signed_frame C j)] at hH
    have hy : ((C.atlas.scaling j)⁻¹ • z).im / |(1:ℝ)| = p.val.2 := by
      simp [z,tailLift,Cusps.upperPoint,UpperHalfPlane.im]
    rw [hy] at hH
    have hPoints : (⟨OrbitSurface.projection C.lift.group z,ho⟩ : cuspClassRegionAt C.lift.group (1/4) c) =
        ⟨x,hOuter.symm ▸ hx⟩ := Subtype.ext hX
    have hHx := (congrArg (fun p : cuspClassRegionAt C.lift.group (1/4) c =>
      groupCuspHeight C.lift.group c p.val p.property) hPoints).symm.trans hH
    change classCapFactor C.lift.group c x = relativeFactor C j x
    rw [classCapFactor,dite_eq_left (hOuter.symm ▸ hx),hHx,relativeFactor,dite_eq_left hx]
  · have hq : x ∉ cuspClassRegionAt C.lift.group (1/4) c := fun h => hx (hOuter ▸ h)
    change classCapFactor C.lift.group c x = relativeFactor C j x
    rw [classCapFactor,dite_eq_right hq,relativeFactor,dite_eq_right hx]

/-- The original cap factor, including the old unmodified part, agrees
pointwise with the one on the same finite labelled source. -/
theorem groupCapFactor_eq_capFactor (x : OrbitSurface C.lift.group) :
    groupCapFactor C.lift.group x = capFactor C x := by
  unfold groupCapFactor capFactor
  congr 1
  rw [← (sourceCuspEquiv C).tsum_eq (fun c => classCapFactor C.lift.group c x - 1),
    tsum_fintype]
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun r : ℝ => r - 1) (classCapFactor_eq_relativeFactor C j x))

/-- Models of the modified original metric on arbitrary area and finite
sources agree on every OLD point of their common actual carrier. -/
theorem groupModifiedOldFactor_eq_oldModifiedFactor (x : OrbitSurface C.lift.group) :
    groupModifiedOldFactor C.lift.group x = oldModifiedFactor C x := by
  rw [groupModifiedOldFactor,groupCapFactor_eq_capFactor C,
    WP.V5.Spectral.GlobalCollarFactor.groupGlobalFactor_eq_globalFactor C]
  rfl

end WP.V5.Spectral.CuspRelative
