import Papers.WP.Proof.Geometry.ActualFilledNormal.OldWindowCuspClasses
import Papers.WP.Proof.Geometry.NormalSourceCuspFilling.Labels

/-! True labelled closed cusp tails are read from actual primitive short
parabolics of the same local lift of an old ball. The closed threshold
keeps the original horocycle in the observation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.SourceCuspFilling

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance cuspOldFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance cuspOldFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance cuspOldSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance cuspOldSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- The exact original label of a closed physical cusp tail, at the given
lift of the old point, is detected by some primitive parabolic in that
label's actual conjugacy class, with the literal boundary cutoff. -/
theorem old_point_mem_closed_labelled_cusp_iff (j : Fin C.atlas.count) (z : ℍ)
    (e : ℝ) (he : 0 < e) :
    OrbitSurface.projection C.lift.group z ∈ closure (cuspRegion C.lift.group e (C.atlas.generator j)) ↔
      ∃ a : primitiveParabolics C.lift.group,
        Quotient.mk (parabolicCuspSetoid C.lift.group) a = sourceCuspEquiv C j ∧
        dist z (a.val • z) ≤ 2*e := by
  rw [← sourceCuspEquiv_region C j]
  exact old_point_mem_closed_cuspClass_iff C.lift.group (sourceCuspEquiv C j) z e he

/-- A specified original visible cusp has an original target cusp whose
primitive performs the same physical action under the old lift. The
conjugated primitive has the same displacement at every lifted point. -/
theorem old_window_visible_cusp_transport
    (E : ℍ ≃ᵢ ℍ) (o : ℍ) (s : ℝ)
    (hFwd : ∀ a : C.lift.group, dist (a • o) o < s →
      ∃ b : D.lift.group, ∀ z : ℍ, E (a • z) = b • E z)
    (hBack : ∀ b : D.lift.group, dist (b • E o) (E o) < s →
      ∃ a : C.lift.group, ∀ z : ℍ, E (a • z) = b • E z)
    (z : ℍ) (e : ℝ) (he : 0 < e) (hBudget : 2 * dist z o + 2*e < s)
    (j : Fin C.atlas.count)
    (hj : OrbitSurface.projection C.lift.group z ∈ closure (cuspRegion C.lift.group e (C.atlas.generator j))) :
    ∃ (k : Fin D.atlas.count) (a : primitiveParabolics C.lift.group)
      (b : primitiveParabolics D.lift.group),
      Quotient.mk (parabolicCuspSetoid C.lift.group) a = sourceCuspEquiv C j ∧
      Quotient.mk (parabolicCuspSetoid D.lift.group) b = sourceCuspEquiv D k ∧
      (∀ y : ℍ, E (a.val • y) = b.val • E y) ∧
      dist z (a.val • z) ≤ 2*e ∧
      OrbitSurface.projection D.lift.group (E z) ∈ closure (cuspRegion D.lift.group e (D.atlas.generator k)) := by
  rw [← sourceCuspEquiv_region C j] at hj
  obtain ⟨a,b,ha,hAct,hDist,hTail⟩ := old_window_visible_cuspClass_transport
    C.lift.group D.lift.group E o s hFwd hBack z e he hBudget (sourceCuspEquiv C j) hj
  obtain ⟨k,hk⟩ := (sourceCuspEquiv D).surjective (Quotient.mk (parabolicCuspSetoid D.lift.group) b)
  rw [← hk,sourceCuspEquiv_region D k] at hTail
  exact ⟨k,a,b,ha,hk.symm,hAct,hDist,hTail⟩

end WP.V5.Spectral.ActualFilledNormal
