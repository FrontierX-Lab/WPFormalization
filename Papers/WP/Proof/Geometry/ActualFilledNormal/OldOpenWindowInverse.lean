import Papers.WP.Proof.Geometry.ActualFilledNormal.OldOpenWindowMap
import Papers.WP.Proof.Geometry.ActualFilledNormal.OpenWindowUnion

/-! Inverting the original observed isometry commutes with restricting to
its smaller old open window and passing to the original filled atlas. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel

section ArbitraryArea
variable (G K : Subgroup SL(2, ℝ))
  [DiscreteTopology G] [IsCancelSMul G ℍ] [DiscreteTopology K] [IsCancelSMul K ℍ]

/-- The inverse actual map agrees with the restriction of the inverse of
exactly the same old ambient-ball isometry. -/
theorem groupOldOpenWindowMap_symm_eq_on_target {o p : ℍ} {r W : ℝ}
    (hr : 0 ≤ r) (hPos : 0 < W) (hW : W ≤ r)
    (F : AmbientBall G (OrbitSurface.projection G o) r ≃ᵢ
      AmbientBall K (OrbitSurface.projection K p) r)
    (hRoot : F (ambientBallRoot G (OrbitSurface.projection G o) r hr) =
      ambientBallRoot K (OrbitSurface.projection K p) r hr) :
    let e := groupOldOpenWindowMap G K hr hPos hW F hRoot
    let g := groupOldOpenWindowMap K G hr hPos hW F.symm (F.symm_apply_eq.mpr hRoot.symm)
    EqOn e.symm g e.target := by
  intro e g y hy
  have hy' := hy
  change y ∈ (groupOldOpenWindowMap G K hr hPos hW F hRoot).target at hy'
  rw [groupOldOpenWindowMap_target] at hy'
  obtain ⟨q,hq,rfl⟩ := hy'
  let y' : AmbientBall K (OrbitSurface.projection K p) r := ⟨q,hq.le.trans hW⟩
  let x := F.symm y'
  have hx : x.val ∈ ball (OrbitSurface.projection G o) W := by
    have h := F.dist_eq x (ambientBallRoot G (OrbitSurface.projection G o) r hr)
    rw [hRoot,show F x = y' from F.apply_symm_apply y'] at h
    change dist q (OrbitSurface.projection K p) = dist x.val (OrbitSurface.projection G o) at h
    exact mem_ball.mpr (h ▸ (mem_ball.mp hq))
  have hForward := groupOldOpenWindowMap_apply_point G K hr hPos hW F hRoot x hx
  change e (oldPoint G x.val) = oldPoint K (F x).val at hForward
  rw [show F x = y' from F.apply_symm_apply y'] at hForward
  have hxDom : oldPoint G x.val ∈ e.source := by
    change oldPoint G x.val ∈ (groupOldOpenWindowMap G K hr hPos hW F hRoot).source
    rw [groupOldOpenWindowMap_source]
    exact mem_image_of_mem _ hx
  have hBackward := groupOldOpenWindowMap_apply_point K G hr hPos hW F.symm
    (F.symm_apply_eq.mpr hRoot.symm) y' hq
  change e.symm (oldPoint K q) = g (oldPoint K q)
  rw [hBackward,← hForward,e.left_inv hxDom]

/-- The inverse original open old map also meets the exact tensor test. -/
theorem groupOldOpenWindowMap_tensor_symm {o p : ℍ} {r W : ℝ}
    (hr : 0 < r) (hPos : 0 < W) (hW : W + 1/4 ≤ r)
    (F : AmbientBall G (OrbitSurface.projection G o) r ≃ᵢ
      AmbientBall K (OrbitSurface.projection K p) r)
    (hRoot : F (ambientBallRoot G (OrbitSurface.projection G o) r hr.le) =
      ambientBallRoot K (OrbitSurface.projection K p) r hr.le) :
    GroupFilledTensorPullback K G (groupOldOpenWindowMap G K hr.le hPos (by linarith : W ≤ r) F hRoot).symm := by
  let hW' : W ≤ r := by linarith
  let e := groupOldOpenWindowMap G K hr.le hPos hW' F hRoot
  let hInv := F.symm_apply_eq.mpr hRoot.symm
  let g := groupOldOpenWindowMap K G hr.le hPos hW' F.symm hInv
  have hDomain : e.target = g.source := by
    change (groupOldOpenWindowMap G K hr.le hPos hW' F hRoot).target =
      (groupOldOpenWindowMap K G hr.le hPos hW' F.symm hInv).source
    rw [groupOldOpenWindowMap_target,groupOldOpenWindowMap_source]
  have hEq := groupOldOpenWindowMap_symm_eq_on_target G K hr.le hPos hW' F hRoot
  apply groupFilledTensorPullback_of_agreement_on_open_cover K G e.symm (fun _ : Unit => g)
  · rw [OpenPartialHomeomorph.symm_source,hDomain]
    exact subset_iUnion (fun _ : Unit => g.source) ()
  · intro _
    rw [← hDomain]
    exact hEq
  · intro _
    exact groupOldOpenWindowMap_tensor K G hr hPos hW F.symm hInv

end ArbitraryArea

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance inverseFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance inverseFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance inverseSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance inverseSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- The inverse actual map agrees with the restriction of the inverse of
exactly the same old ambient-ball isometry. -/
theorem actualOldOpenWindowMap_symm_eq_on_target {o p : ℍ} {r W : ℝ}
    (hr : 0 ≤ r) (hPos : 0 < W) (hW : W ≤ r)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hRoot : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr) :
    let e := actualOldOpenWindowMap C D hr hPos hW F hRoot
    let g := actualOldOpenWindowMap D C hr hPos hW F.symm (F.symm_apply_eq.mpr hRoot.symm)
    EqOn e.symm g e.target :=
  groupOldOpenWindowMap_symm_eq_on_target C.lift.group D.lift.group hr hPos hW F hRoot

/-- The inverse original open old map also meets the exact tensor test. -/
theorem actualOldOpenWindowMap_tensor_symm {o p : ℍ} {r W : ℝ}
    (hr : 0 < r) (hPos : 0 < W) (hW : W + 1/4 ≤ r)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hRoot : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr.le) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr.le) :
    FilledTensorPullback D C (actualOldOpenWindowMap C D hr.le hPos (by linarith : W ≤ r) F hRoot).symm := by
  simpa only [FilledTensorPullback,GroupFilledTensorPullback,actualOldOpenWindowMap,
    filledLocalCoordinateMap,WP.V5.Spectral.FilledWeightCocycle.groupPointCoefficient_eq_pointCoefficient] using
    groupOldOpenWindowMap_tensor_symm C.lift.group D.lift.group hr hPos hW F hRoot

end WP.V5.Spectral.ActualFilledNormal
