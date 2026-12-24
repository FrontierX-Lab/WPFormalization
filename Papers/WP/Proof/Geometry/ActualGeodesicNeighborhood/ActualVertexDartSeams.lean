import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ProjectedVertexRailGerms
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.DartRibbonGluing

/-! The original rotation's endpoint equivalence is exactly the seam
where the two actual local vertex rails share a positive radial fiber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood.ActualVertexRailChart

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable {N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)} {R : NetworkRotation N}
variable {p : OrbitSurface Γ} {angle : DartAt N p → ℝ}
variable (C : ActualVertexRailChart N R p angle)

/-- The raw successor seam joins precisely the original end of the
incoming dart to the start of the next boundary-walk dart. -/
theorem original_dart_seam (i : Fin C.n) :
    Quot.mk (boundaryWalkRelation N R) (reverseDart N (C.dart i).val,1) =
      Quot.mk (boundaryWalkRelation N R) ((C.dart (finRotate C.n i)).val,0) := by
  apply Quot.sound
  change (1 : I) = 1 ∧ ((C.dart (finRotate C.n i)).val,0) =
    (R.face N (reverseDart N (C.dart i).val),0)
  refine ⟨rfl,Prod.ext ?_ rfl⟩
  change (C.dart (finRotate C.n i)).val = R.successor (reverseDart N (reverseDart N (C.dart i).val))
  rw [←(C.successor i)]
  congr 1
  obtain ⟨e,b⟩ := (C.dart i).val
  cases b <;> rfl

/-- The written longitudinal ray coordinate distinguishes all
nonnegative travel parameters of the same original lifted dart. -/
theorem injectiveOn_extended_ray_coordinate (i : Fin C.n) :
    InjOn (fun t : ℝ =>
      kleinRayCoordinate (klein C.center) (angle (C.dart i)) (klein (C.lift i t))) (Ici 0) := by
  intro s hs t ht he
  have hs' := (C.extended_ray i s hs).2.2
  have ht' := (C.extended_ray i t ht).2.2
  rw [show kleinRayCoordinate (klein C.center) (angle (C.dart i)) (klein (C.lift i s)) =
    kleinRayCoordinate (klein C.center) (angle (C.dart i)) (klein (C.lift i t)) from he] at hs'
  exact (C.lift_isometry i).injective (klein_injective (hs'.trans ht'.symm))

/-- The exact original graph length coordinate vanishes only at the
written lifted vertex, throughout the actual outgoing half-edge. -/
theorem extended_ray_coordinate_eq_zero_iff (i : Fin C.n) {t : ℝ} (ht : 0 ≤ t) :
    kleinRayCoordinate (klein C.center) (angle (C.dart i)) (klein (C.lift i t)) = 0 ↔ t = 0 := by
  have h := C.extended_ray i t ht
  exact ⟨fun he => le_antisymm (not_lt.mp (fun hPos => (h.2.1.mpr hPos).ne' he)) ht,
    fun he => le_antisymm (not_lt.mp (fun hPos => (h.2.1.mp hPos).ne' he)) h.1⟩

end WP.V5.Stage1.GeodesicNeighborhood.ActualVertexRailChart
